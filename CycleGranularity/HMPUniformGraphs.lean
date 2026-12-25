module
public import CycleGranularity.HMPUniformSets

@[expose] public section
namespace HMPUniform
open CycleGranular

/-- Ordinary path independence in a contiguous interval of edge labels. -/
def PathOK (lo n : ℕ) (S : Selection) : Prop :=
  (∀ e ∈ S, lo ≤ e ∧ e < lo+n) ∧ ∀ e ∈ S, e+1 ∉ S

/-- Ordinary simple-cycle independence on n+3 vertices. -/
def CycleOK (lo n : ℕ) (S : Selection) : Prop :=
  PathOK lo (n+3) S ∧ ¬(lo ∈ S ∧ lo+n+2 ∈ S)

theorem encode_pathOK : ∀ (n lo : ℕ) (t : P n), PathOK lo n (encodeP lo n t)
  | 0, lo, t => by simp [PathOK, encodeP]
  | 1, lo, false => by simp [PathOK, encodeP]
  | 1, lo, true => by simp [PathOK, encodeP]
  | n+2, lo, .inl t => ⟨encode_bounds _ _ _, (encode_pathOK (n+1) (lo+1) t).2⟩
  | n+2, lo, .inr t => by
    refine ⟨encode_bounds _ _ _, ?_⟩
    intro e he he'
    change e ∈ insert lo (encodeP (lo+2) n t) at he
    change e+1 ∈ insert lo (encodeP (lo+2) n t) at he'
    rcases Finset.mem_insert.mp he with h|h <;> rcases Finset.mem_insert.mp he' with h'|h'
    · omega
    · have h'' := (encode_bounds n (lo+2) t _ h').1; omega
    · have h'' := (encode_bounds n (lo+2) t _ h).1; omega
    · exact (encode_pathOK n (lo+2) t).2 e h h'

theorem exists_encode_path : ∀ (n lo : ℕ) (S : Selection), PathOK lo n S → pathFaces lo n S
  | 0, lo, S, h => by
    refine ⟨(), ?_⟩
    change ∅ = S
    apply Eq.symm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he; have he' := h.1 e he; omega
  | 1, lo, S, h => by
    by_cases hl : lo ∈ S
    · refine ⟨true, ?_⟩
      change {lo} = S
      apply Eq.symm
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hl, ?_⟩
      intro e he; have he' := h.1 e he; omega
    · refine ⟨false, ?_⟩
      change ∅ = S
      apply Eq.symm
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he; have he' := h.1 e he; have : e = lo := by omega
      exact hl (this ▸ he)
  | n+2, lo, S, h => by
    by_cases hl : lo ∈ S
    · have h' : PathOK (lo+2) n (S.erase lo) := by
        constructor
        · intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          have hbd := h.1 e he
          have hnext := h.2 lo hl
          have hx : e ≠ lo+1 := fun hh => hnext (hh ▸ he)
          omega
        · intro e he he'; exact h.2 _ (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he').2
      obtain ⟨x, hx⟩ := exists_encode_path n (lo+2) _ h'
      refine ⟨.inr x, ?_⟩
      change insert lo (encodeP (lo+2) n x) = S
      rw [hx, Finset.insert_erase hl]
    · have h' : PathOK (lo+1) (n+1) S := by
        refine ⟨?_, h.2⟩
        intro e he
        have hbd := h.1 e he
        have hne : e ≠ lo := fun hh => hl (hh ▸ he)
        omega
      obtain ⟨x, hx⟩ := exists_encode_path (n+1) (lo+1) _ h'
      exact ⟨.inl x, hx⟩

theorem pathFaces_iff (lo n : ℕ) (S : Selection) : pathFaces lo n S ↔ PathOK lo n S := by
  refine ⟨?_, exists_encode_path n lo S⟩
  rintro ⟨x,rfl⟩
  exact encode_pathOK n lo x

theorem cycleFaces_iff (lo n : ℕ) (S : Selection) : cycleFaces lo n S ↔ CycleOK lo n S := by
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | inl t =>
      have h := encode_pathOK (n+2) (lo+1) t
      refine ⟨⟨?_,h.2⟩, ?_⟩
      · intro e he; have hbd := h.1 _ he; omega
      · rintro ⟨hl,_⟩; exact below_notMem (lo+1) lo _ _ (by omega) hl
    | inr t =>
      change CycleOK lo n (insert lo (encodeP (lo+2) n t))
      have h := encode_pathOK n (lo+2) t
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl|he
        · omega
        · have hb := h.1 _ he; omega
      · intro e he he'
        rcases Finset.mem_insert.mp he with h1|h1 <;> rcases Finset.mem_insert.mp he' with h2|h2
        · omega
        · have hb := h.1 _ h2; omega
        · have hb := h.1 _ h1; omega
        · exact h.2 _ h1 h2
      · rintro ⟨_,he⟩
        rcases Finset.mem_insert.mp he with h1|h1
        · omega
        · have hb := h.1 _ h1; omega
  · rintro ⟨hp,hends⟩
    by_cases hl : lo ∈ S
    · have h' : PathOK (lo+2) n (S.erase lo) := by
        constructor
        · intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          have hb := hp.1 _ he
          have hn := hp.2 lo hl
          have h2 : e ≠ lo+1 := fun h => hn (h ▸ he)
          have h3 : e ≠ lo+n+2 := fun h => hends ⟨hl,h ▸ he⟩
          omega
        · intro e he he'; exact hp.2 _ (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he').2
      obtain ⟨t, ht⟩ := exists_encode_path n (lo+2) _ h'
      refine ⟨.inr t, ?_⟩
      change insert lo (encodeP (lo+2) n t) = S
      rw [ht, Finset.insert_erase hl]
    · have h' : PathOK (lo+1) (n+2) S := by
        refine ⟨?_,hp.2⟩
        intro e he; have hbd := hp.1 e he
        have hne : e ≠ lo := fun h => hl (h ▸ he); omega
      obtain ⟨t, ht⟩ := exists_encode_path (n+2) (lo+1) _ h'
      exact ⟨.inl t, ht⟩

/-- Successor on a finite interval with wrap at the right endpoint. -/
private theorem succ_mod_iff {N e i : ℕ} (he : e < N) (hi : i < N) :
    (e+1)%N = i ↔ (e+1=i) ∨ (e+1=N ∧ i=0) := by
  by_cases h : e+1 = N
  · constructor
    · intro hh; right; refine ⟨h,?_⟩; rw [← hh,h,Nat.mod_self]
    · rintro (hleft | ⟨_,hi'⟩)
      · exact (Nat.ne_of_lt hi (hleft.symm.trans h)).elim
      · rw [h,Nat.mod_self,hi']
  · have hlt : e+1<N := by omega
    rw [Nat.mod_eq_of_lt hlt]; simp [h]

theorem uniformAllowed_iff (n : ℕ) (S : Selection) :
    cycleAllowed (n+3) (fun _ => 1) S ↔ CycleOK 0 n S := by
  classical
  constructor
  · rintro ⟨hbd,hdeg⟩
    have bd (e : ℕ) (he : e ∈ S) : e < n+3 := Finset.mem_range.mp (hbd he)
    have uniq (i : Fin (n+3)) {a b : ℕ} (ha : a∈S) (hb : b∈S)
        (ia : cyclicIncidence (n+3) i.val a) (ib : cyclicIncidence (n+3) i.val b) : a=b := by
      have hh := (hdeg i).1
      change (S.filter (cyclicIncidence (n+3) i.val)).card ≤ 1 at hh
      exact Finset.card_le_one_iff.mp hh (Finset.mem_filter.mpr ⟨ha,ia⟩) (Finset.mem_filter.mpr ⟨hb,ib⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he; have := bd e he; omega
    · intro e he hs
      have hb := bd (e+1) hs
      have hh := uniq ⟨e+1,hb⟩ he hs (.inr (Nat.mod_eq_of_lt hb)) (.inl rfl)
      omega
    · simp only [Nat.zero_add]
      rintro ⟨h0,hs⟩
      have hlast : cyclicIncidence (n+3) 0 (n+2) := Or.inr (Nat.mod_self _)
      have hh := uniq ⟨0, by omega⟩ h0 hs (.inl rfl) hlast
      omega
  · rintro ⟨⟨hbd,hadj⟩,hends⟩
    have bd (e : ℕ) (he : e ∈ S) : e < n+3 := by have := hbd e he; omega
    have hno (a b : ℕ) (ha : a∈S) (hb : b∈S) (hs : (a+1)%(n+3)=b) : False := by
      obtain h|⟨h,h0⟩ := (succ_mod_iff (bd _ ha) (bd _ hb)).mp hs
      · exact hadj a ha (h.symm ▸ hb)
      · apply hends
        have ha' : a = 0+n+2 := by omega
        exact ⟨h0 ▸ hb, ha' ▸ ha⟩
    refine ⟨fun e he => Finset.mem_range.mpr (bd e he), ?_⟩
    intro i
    refine ⟨?_, by change 1 ≤ degreeIn (n+3) S i.val + 1; omega⟩
    change (S.filter (cyclicIncidence (n+3) i.val)).card ≤ 1
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,ia⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,ib⟩ := Finset.mem_filter.mp hb
    rcases ia with i1|i1 <;> rcases ib with i2|i2
    · omega
    · exact (hno b a hb ha (i2.trans i1.symm)).elim
    · exact (hno a b ha hb (i1.trans i2.symm)).elim
    · have ha' := (succ_mod_iff (bd _ ha) i.isLt).mp i1
      have hb' := (succ_mod_iff (bd _ hb) i.isLt).mp i2
      omega

theorem uniform_cycle_exact (n : ℕ) (j : ℤ) (hj : ¬ AllowedC (n+3) j) :
    exactAt (cycleAllowed (n+3) (fun _ => 1)) j := by
  have he : cycleAllowed (n+3) (fun _ => 1) = cycleFaces 0 n := by
    funext S; exact propext ((uniformAllowed_iff n S).trans (cycleFaces_iff 0 n S).symm)
  rw [he]
  exact exactAt_cycle 0 n j hj

theorem uniform_cycle_granular (n : ℕ) : granular (cycleAllowed (n+3) (fun _ => 1)) := by
  let j : ℤ := ((n:ℤ)+4)/3
  refine ⟨j, ?_⟩
  intro i hi
  apply uniform_cycle_exact
  unfold AllowedC
  dsimp [j] at hi
  push_cast
  omega

end HMPUniform
