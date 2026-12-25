module
public import CycleGranularity.HMPMaskedSets
public import CycleGranularity.Relabel
public import CycleGranularity.CubeBasics

@[expose] public section
namespace HMPUniform.Mask
open CycleGranular
open scoped BigOperators

private theorem graded_adj (ok : Selection → Prop) (k : ℕ) (j : ℤ) (f : Cochain)
    (hf : graded ok j f) : graded (fun s => ok (relabel k s)) j (relabelFun k f) := by
  intro s hs; unfold relabelFun
  rw [hf (relabel k s) (by simpa only [relabel_card] using hs),mul_zero]

private theorem diff_adj (ok : Selection → Prop) (k : ℕ) (f : Cochain) :
    diff (fun s => ok (relabel k s)) (relabelFun k f) = relabelFun k (diff ok f) := by
  classical
  funext s; by_cases hs : ok (relabel k s)
  · simp only [diff, hs, if_true, relabelFun, Finset.mul_sum]
    change _ = ∑ e ∈ s.map (adjacent k).toEmbedding, _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e he
    simp only [Equiv.coe_toEmbedding, relabel_erase]
    rw [←mul_assoc, relabel_incidence k e s he, mul_assoc]
  · simp [diff, relabelFun, hs]

private theorem granular_adj (ok : Selection → Prop) (k : ℕ) :
    granular ok ↔ granular (fun s => ok (relabel k s)) := by
  have ex (j : ℤ) : exactAt ok j ↔ exactAt (fun s => ok (relabel k s)) j := by
    apply exactAt_transport (relabelFun k) (relabelFun k)
    · exact graded_adj ok k
    · intro d f hf
      simpa only [relabel_invol] using graded_adj (fun s => ok (relabel k s)) k d f hf
    · exact fun _ f _ => relabelFun_invol k f
    · exact fun _ f _ => relabelFun_invol k f
    · exact fun _ f _ => diff_adj ok k f
    · intro _ f _
      simpa only [relabel_invol] using diff_adj (fun s => ok (relabel k s)) k f
    · funext s; simp [relabelFun]
    · funext s; simp [relabelFun]
  constructor <;> rintro ⟨j,hj⟩ <;> refine ⟨j,fun i hi => ?_⟩
  · exact (ex i).mp (hj i hi)
  · exact (ex i).mpr (hj i hi)

/-- Left-rotate labels 0 through k once, fixing larger labels. -/
def shift (k e : ℕ) := if e=0 then k else if e≤k then e-1 else e
def back (k e : ℕ) := if e=k then 0 else if e<k then e+1 else e
def csucc (k e : ℕ) := if e=k then 0 else e+1

private theorem shift_back (k e : ℕ) : shift k (back k e) = e := by
  by_cases h : e=k
  · subst e; simp [shift,back]
  · by_cases hh : e<k
    · have hb : e+1 ≤ k := by omega
      simp [shift,back,h,hh,hb]
    · have hn : e≠0 := by omega
      have hg : ¬e≤k := by omega
      simp [shift,back,h,hh,hn,hg]
private theorem back_shift (k e : ℕ) : back k (shift k e) = e := by
  simp only [shift,back]; split_ifs <;> omega
private theorem shift_le_iff (k e : ℕ) : shift k e ≤ k ↔ e≤k := by
  simp only [shift]; split_ifs <;> omega
private theorem shift_succ (k e : ℕ) (he : e≤k) :
    shift k (csucc k e) = csucc k (shift k e) := by
  by_cases h : e=k
  · subst e; cases k <;> simp [shift,csucc]
  · by_cases h0 : e=0
    · subst e; have hk : 1≤k := by omega
      simp [shift,csucc,h,Ne.symm h,hk]
    · have hs : e+1≤k := by omega
      have hne : e-1≠k := by omega
      simp [shift,csucc,h,h0,he,hs,hne] <;> omega

private theorem shift_step (k e : ℕ) : adjacent k (shift k e) = shift (k+1) e := by
  rw [adjacent_apply]; unfold shift; split_ifs <;> omega
private theorem back_step (k e : ℕ) : back k (adjacent k e) = back (k+1) e := by
  rw [adjacent_apply]; unfold back; split_ifs <;> omega

def unrotate : ℕ → Selection → Selection
  | 0,s => s
  | k+1,s => unrotate k (relabel k s)

def rotate : ℕ → Selection → Selection
  | 0,s => s
  | k+1,s => relabel k (rotate k s)

@[simp] theorem mem_unrotate : ∀ (k e : ℕ) (s : Selection), e∈unrotate k s ↔ shift k e∈s
  | 0,e,s => by
    have h : shift 0 e=e := by unfold shift; split_ifs <;> omega
    simp [unrotate,h]
  | k+1,e,s => by rw [unrotate, mem_unrotate k, mem_relabel, shift_step]

@[simp] theorem mem_rotate : ∀ (k e : ℕ) (s : Selection), e∈rotate k s ↔ back k e∈s
  | 0,e,s => by
    have h : back 0 e=e := by unfold back; split_ifs <;> omega
    simp [rotate,h]
  | k+1,e,s => by rw [rotate, mem_relabel, mem_rotate k, back_step]

private theorem granular_shift : ∀ (k : ℕ) (ok : Selection → Prop),
    granular ok ↔ granular (fun s => ok (unrotate k s))
  | 0, _ => Iff.rfl
  | k+1, ok => (granular_shift k ok).trans (granular_adj (fun s => ok (unrotate k s)) k)

private def Cyc (k : ℕ) (s : Selection) : Prop := ∀ e∈s, e≤k ∧ csucc k e∉s

private theorem allowed_cyc (n : ℕ) (s : Selection) :
    cycleAllowed (n+3) (fun _ => 1) s ↔ Cyc (n+2) s := by
  rw [uniformAllowed_iff]
  constructor
  · rintro ⟨⟨bd,adj⟩,ends⟩ e he
    have hb := bd e he
    refine ⟨by omega, ?_⟩
    by_cases hk : e=n+2
    · subst e; simp only [csucc,if_pos rfl]; intro hz
      exact ends ⟨hz,by simpa using he⟩
    · simpa only [csucc,if_neg hk] using adj e he
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e he; have := (h e he).1; omega
    · intro e he hn
      have eh := (h e he).2
      have en := (h (e+1) hn).1
      have ne : e ≠ n+2 := by omega
      exact eh (by simpa only [csucc,if_neg ne] using hn)
    · simp only [Nat.zero_add]
      rintro ⟨hz,hl⟩
      exact (h _ hl).2 (by simpa [csucc] using hz)

private theorem cyc_shift (k : ℕ) (s : Selection) : Cyc k (unrotate k s) ↔ Cyc k s := by
  constructor
  · intro h e he
    have hb : back k e ∈ unrotate k s := (mem_unrotate _ _ _).mpr (by simpa [shift_back] using he)
    obtain ⟨bd,ha⟩ := h _ hb
    have ebd : e≤k := by simpa [shift_back] using (shift_le_iff _ _).mpr bd
    refine ⟨ebd, ?_⟩; intro hs
    apply ha; apply (mem_unrotate _ _ _).mpr
    simpa [shift_succ k (back k e) bd, shift_back] using hs
  · intro h e he
    obtain ⟨bd,ha⟩ := h _ ((mem_unrotate _ _ _).mp he)
    have ebd := (shift_le_iff _ _).mp bd
    refine ⟨ebd,?_⟩; intro hs
    apply ha
    simpa only [shift_succ _ _ ebd] using (mem_unrotate _ _ _).mp hs

private theorem sub_shift (k : ℕ) (s free : Selection) :
    unrotate k s ⊆ free ↔ s ⊆ rotate k free := by
  constructor
  · intro h a ha
    apply (mem_rotate _ _ _).mpr
    apply h; apply (mem_unrotate _ _ _).mpr
    simpa only [shift_back] using ha
  · intro h a ha
    have h' := (mem_rotate _ _ _).mp (h ((mem_unrotate _ _ _).mp ha))
    simpa only [back_shift] using h'

private theorem granular_rotated (n : ℕ) (free : Selection) :
    granular (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆free) ↔
    granular (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆rotate (n+2) free) := by
  rw [granular_shift (n+2) (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆free)]
  have he : (fun s => cycleAllowed (n+3) (fun _ => 1) (unrotate (n+2) s) ∧ unrotate (n+2) s⊆free) =
      fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆rotate (n+2) free := by
    funext s; apply propext
    rw [allowed_cyc n (unrotate (n+2) s), allowed_cyc n s, cyc_shift, sub_shift]
  rw [he]

private theorem granular_blocked (n : ℕ) : ∀ (b : ℕ) (free : Selection), b≤n+2 → b∉free →
    granular (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆free)
  | 0, free, _, h => granular_cycle_blocked_end n free (.inl h)
  | b+1, free, hb, h => by
    apply (granular_rotated n free).mpr
    apply granular_blocked n b (rotate (n+2) free) (by omega)
    intro hh; apply h
    have h' := (mem_rotate _ _ _).mp hh
    have hlt : b<n+2 := by omega
    simpa only [back,if_neg (Nat.ne_of_lt hlt),if_pos hlt] using h'

/-- The full masked cycle, arbitrary free sites and no graph-theoretic
side-conditions. If there is a missing site the signed coordinate shift
moves it to zero; otherwise we use the all-sites cycle calculation. -/
theorem granular_cycle (n : ℕ) (free : Selection) :
    granular (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆free) := by
  classical
  by_cases h : ∀ b≤n+2, b∈free
  · have he : (fun s => cycleAllowed (n+3) (fun _ => 1) s ∧ s⊆free) =
        cycleAllowed (n+3) (fun _ => 1) := by
      funext s; apply propext
      exact ⟨And.left, fun hs => ⟨hs, fun e he => h e (by have := Finset.mem_range.mp (hs.1 he); omega)⟩⟩
    rw [he]; exact uniform_cycle_granular n
  · push_neg at h
    obtain ⟨b,hb,hb'⟩ := h
    exact granular_blocked n b free hb hb'

end HMPUniform.Mask
