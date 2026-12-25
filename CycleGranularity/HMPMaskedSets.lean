module
public import CycleGranularity.HMPUniformGraphs
public import CycleGranularity.HMPMasked

@[expose] public section
namespace HMPUniform.Mask
open CycleGranular

def sites (lo : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | false::r => sites (lo+1) r
  | true::r => insert lo (sites (lo+1) r)

theorem sites_lower : ∀ (r : List Bool) (lo e : ℕ), e ∈ sites lo r → lo ≤ e
  | [], _, _, h => by simp [sites] at h
  | false::r, lo, e, he => by have := sites_lower r (lo+1) e he; omega
  | true::r, lo, e, he => by
    change e ∈ insert lo (sites (lo+1) r) at he
    rcases Finset.mem_insert.mp he with rfl|he
    · omega
    · have := sites_lower r (lo+1) e he; omega

def E (lo : ℕ) (r : List Bool) (x : P r) : Selection :=
  encodeP lo r.length (forget r x)

@[simp] theorem E_block (lo : ℕ) (r : List Bool) (x : P r) :
    E lo (false::r) x = E (lo+1) r x := by
  exact encode_prepend0 r.length lo (forget r x)

@[simp] theorem E_left (lo : ℕ) (b : Bool) (r : List Bool) (x : P (b::r)) :
    E lo (true::b::r) (.inl x) = E (lo+1) (b::r) x := rfl

@[simp] theorem E_right (lo : ℕ) (b : Bool) (r : List Bool) (x : P r) :
    E lo (true::b::r) (.inr x) = insert lo (E (lo+2) r x) := rfl

theorem sites_tail_sub (b : Bool) (lo : ℕ) (r : List Bool) :
    sites (lo+1) r ⊆ sites lo (b::r) := by
  cases b with
  | false => exact fun _ h => h
  | true => exact Finset.subset_insert _ _

theorem E_sub : ∀ (r : List Bool) (lo : ℕ) (x : P r), E lo r x ⊆ sites lo r
  | [], _, _ => by simp [E,forget,encodeP]
  | false::r, lo, x => by
    intro e he
    apply E_sub r (lo+1) x
    exact (E_block lo r x) ▸ he
  | [true], lo, false => by simp [E,forget,encodeP]
  | [true], lo, true => by simp [E,forget,encodeP,sites]
  | true::b::r, lo, .inl t => (E_sub (b::r) (lo+1) t).trans (sites_tail_sub true lo (b::r))
  | true::b::r, lo, .inr t => by
    change insert lo (E (lo+2) r t) ⊆ insert lo (sites (lo+1) (b::r))
    apply Finset.insert_subset_insert
    exact (E_sub r (lo+2) t).trans (sites_tail_sub b (lo+1) r)

/-- Any path-independent selection using only available sites has a
canonical representative in the compressed masked-path state space. -/
theorem E_surj : ∀ (r : List Bool) (lo : ℕ) (S : Selection),
    PathOK lo r.length S → S ⊆ sites lo r → ∃ x, E lo r x = S
  | [], lo, S, _, hs => by
    refine ⟨(),?_⟩
    change ∅ = S
    exact (Finset.subset_empty.mp hs).symm
  | false::r, lo, S, hp, hs => by
    have hp' : PathOK (lo+1) r.length S := by
      refine ⟨?_,hp.2⟩; intro e he
      have h₁ := sites_lower r (lo+1) _ (hs he)
      have h₂ := hp.1 _ he
      simp only [List.length_cons] at h₂; omega
    obtain ⟨x,hx⟩ := E_surj r (lo+1) S hp' hs
    exact ⟨x,(E_block lo r x).trans hx⟩
  | [true], lo, S, hp, _ => by
    obtain ⟨x,hx⟩ := exists_encode_path 1 lo S hp
    cases x with
    | false => exact ⟨false,hx⟩
    | true => exact ⟨true,hx⟩
  | true::b::r, lo, S, hp, hs => by
    by_cases hl : lo∈S
    · have hp' : PathOK (lo+2) r.length (S.erase lo) := by
        refine ⟨?_, ?_⟩
        · intro e he
          obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
          have hbd := hp.1 _ he; have hnext := hp.2 lo hl
          have hne' : e ≠ lo+1 := fun hh => hnext (hh ▸ he)
          simp only [List.length_cons] at hbd; omega
        · intro e he hsucc
          exact hp.2 e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp hsucc).2
      have hs' : S.erase lo ⊆ sites (lo+2) r := by
        intro e he
        obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
        have hx := hs he
        have hnext := hp.2 lo hl
        have hne' : e ≠ lo+1 := fun hh => hnext (hh ▸ he)
        cases b <;> simpa [sites, hne, hne'] using hx
      obtain ⟨x,hx⟩ := E_surj r (lo+2) _ hp' hs'
      refine ⟨.inr x,?_⟩; rw [E_right, hx, Finset.insert_erase hl]
    · have hp' : PathOK (lo+1) (b::r).length S := by
        refine ⟨?_,hp.2⟩; intro e he
        have hbd := hp.1 _ he; have hne : e ≠ lo := fun hh => hl (hh ▸ he)
        simp only [List.length_cons] at *; omega
      have hs' : S ⊆ sites (lo+1) (b::r) := by
        intro e he
        have h := hs he
        change e ∈ insert lo (sites (lo+1) (b::r)) at h
        rcases Finset.mem_insert.mp h with h|h
        · exact (hl (h ▸ he)).elim
        · exact h
      obtain ⟨x,hx⟩ := E_surj (b::r) (lo+1) S hp' hs'
      exact ⟨.inl x,hx⟩

theorem E_iff (r : List Bool) (lo : ℕ) (S : Selection) :
    (∃ t, E lo r t = S) ↔ PathOK lo r.length S ∧ S ⊆ sites lo r := by
  refine ⟨?_, fun h => E_surj _ _ _ h.1 h.2⟩
  rintro ⟨t,rfl⟩
  exact ⟨encode_pathOK r.length lo (forget r t), E_sub r lo t⟩

theorem granular_sites (r : List Bool) (lo : ℕ) :
    granular (fun S => PathOK lo r.length S ∧ S ⊆ sites lo r) := by
  have he : (fun S => PathOK lo r.length S ∧ S ⊆ sites lo r) =
      fun S => ∃ t, E lo r t = S := by funext S; exact propext (E_iff r lo S).symm
  rw [he]; refine ⟨pivot r,?_⟩
  intro j hj
  apply transport_exact (E lo r) (w r) (D r) j
  · intro x y h; exact forget_inj r (encode_injective r.length lo h)
  · intro x; exact (encode_card r.length lo (forget r x)).trans (forget_weight r x)
  · intro f x
    exact (forget_comm r (fun t => f (encodeP lo r.length t)) x).trans
      (d_encodeP r.length lo f (forget r x))
  · exact exactP r j hj

/-- Ordered mask corresponding to arbitrary free labels in an interval. -/
def build (free : Finset ℕ) (lo : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (lo ∈ free) :: build free (lo+1) n

@[simp] theorem length_build (free : Finset ℕ) :
    ∀ (n lo : ℕ), (build free lo n).length = n
  | 0, _ => rfl
  | n+1, lo => by simp [build, length_build free n (lo+1)]

theorem mem_sites_build (free : Finset ℕ) :
    ∀ (n lo e : ℕ), e ∈ sites lo (build free lo n) ↔ e ∈ free ∧ lo ≤ e ∧ e < lo+n
  | 0, lo, e => by simp [build,sites] <;> omega
  | n+1, lo, e => by
    by_cases h : lo∈free
    · simp only [build, h, decide_true, sites, Finset.mem_insert, mem_sites_build free n (lo+1)]
      by_cases he : e=lo
      · subst e; simp [h]
      · simp only [he, false_or]
        constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by omega,by omega⟩
    · simp only [build, h, decide_false, sites, mem_sites_build free n (lo+1)]
      by_cases he : e=lo
      · subst e; simp [h]
      · constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by omega,by omega⟩

theorem granular_path (lo n : ℕ) (free : Selection) :
    granular (fun S => PathOK lo n S ∧ S ⊆ free) := by
  have hs := granular_sites (build free lo n) lo
  simp only [length_build] at hs
  convert hs using 1
  funext S; apply propext
  constructor
  · rintro ⟨hp,hsub⟩; refine ⟨hp,?_⟩
    intro e he; exact (mem_sites_build free n lo e).mpr ⟨hsub he,hp.1 _ he⟩
  · rintro ⟨hp,hsub⟩; refine ⟨hp,?_⟩
    intro e he; exact ((mem_sites_build free n lo e).mp (hsub he)).1

/-- When an endpoint site is unavailable the cyclic closing constraint is
vacuous, leaving precisely an ordinary masked path. -/
theorem granular_cycle_blocked_end (n : ℕ) (free : Selection)
    (h : 0 ∉ free ∨ n+2 ∉ free) :
    granular (fun S => cycleAllowed (n+3) (fun _ => 1) S ∧ S ⊆ free) := by
  have he : (fun S => cycleAllowed (n+3) (fun _ => 1) S ∧ S ⊆ free) =
      fun S => PathOK 0 (n+3) S ∧ S ⊆ free := by
    funext S; apply propext; rw [uniformAllowed_iff]; change ( _ ∧ _) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨hp,_⟩,hs⟩; exact ⟨hp,hs⟩
    · rintro ⟨hp,hs⟩; refine ⟨⟨hp,?_⟩,hs⟩; simp only [Nat.zero_add]
      rintro ⟨a,b⟩; rcases h with h|h
      · exact h (hs a)
      · exact h (hs b)
  rw [he]; exact granular_path 0 (n+3) free
end HMPUniform.Mask
