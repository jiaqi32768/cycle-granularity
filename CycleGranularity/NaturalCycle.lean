module
public import CycleGranularity.Core
public import CycleGranularity.CubeSquare
public import CycleGranularity.MonotoneRelabel

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def prev (n i : ℕ) : ℕ := if i=0 then n-1 else i-1

def next (n i : ℕ) : ℕ := (i+1)%n

def bit (S : Selection) (e : ℕ) : ℕ := if e∈S then 1 else 0

def pairAllowed (w l r : ℕ) (S : Selection) : Prop :=
  bit S l + bit S r ≤ w ∧ w ≤ bit S l + bit S r + 1

def naturalCycle (n : ℕ) (w : ℕ → ℕ) (S : Selection) : Prop :=
  S ⊆ Finset.range n ∧ ∀ i<n, pairAllowed (w i) (prev n i) i S

lemma prev_lt {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) : prev n i<n := by
  unfold prev; split <;> omega
lemma prev_ne {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) : prev n i ≠ i := by
  unfold prev; split <;> omega

lemma inc_iff_prev {n e i : ℕ} (hn : 3≤n) (he : e<n) (hi : i<n) :
    cyclicIncidence n i e ↔ e=i ∨ e=prev n i := by
  unfold cyclicIncidence prev
  by_cases h : i=0
  · subst i
    simp only [if_true]
    by_cases H : e+1<n
    · rw [Nat.mod_eq_of_lt H]
      omega
    · have : e+1=n := by omega
      rw [this,Nat.mod_self]
      omega
  · simp only [h,if_false]
    by_cases H : e+1<n
    · rw [Nat.mod_eq_of_lt H]
      omega
    · have : e+1=n := by omega
      rw [this,Nat.mod_self]
      omega

lemma degreeIn_bits {n i : ℕ} (hn : 3≤n) (hi : i<n)
    {S : Selection} (hs : S ⊆ Finset.range n) :
    degreeIn n S i = bit S (prev n i)+bit S i := by
  classical
  unfold degreeIn bit
  let l := prev n i
  have hl : l ≠ i := prev_ne hn hi
  have eq : S.filter (cyclicIncidence n i) =
      (if l∈S then {l} else ∅) ∪ (if i∈S then {i} else ∅) := by
    ext e
    have m1 : e ∈ (if l∈S then ({l}:Selection) else ∅) ↔ e=l ∧ l∈S := by
      by_cases H : l∈S <;> simp [H]
    have m2 : e ∈ (if i∈S then ({i}:Selection) else ∅) ↔ e=i ∧ i∈S := by
      by_cases H : i∈S <;> simp [H]
    simp only [Finset.mem_filter,Finset.mem_union,m1,m2]
    constructor
    · rintro ⟨he,H⟩
      rcases (inc_iff_prev hn (Finset.mem_range.mp (hs he)) hi).mp H with H|H
      · exact Or.inr ⟨H,H ▸ he⟩
      · exact Or.inl ⟨H,by simpa [l,← H] using he⟩
    · rintro (⟨H,h⟩|⟨H,h⟩)
      · subst e
        exact ⟨h,(inc_iff_prev hn (prev_lt hn hi) hi).mpr (Or.inr rfl)⟩
      · subst e
        exact ⟨h,(inc_iff_prev hn hi hi).mpr (Or.inl rfl)⟩
  rw [eq]
  by_cases h1 : l ∈ S <;> by_cases h2 : i ∈ S <;>
    simp [h1,h2,hl,show i≠l from hl.symm,l]

def extendWeight {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) : ℕ :=
  if hi : i<n then μ ⟨i,hi⟩ else 0

theorem cycle_natural_equiv (n : ℕ) (hn : 3≤n) (μ : Fin n → ℕ) (S : Selection) :
    cycleAllowed n μ S ↔ naturalCycle n (extendWeight μ) S := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro i hi
    have H := h ⟨i,hi⟩
    rw [degreeIn_bits hn hi hs] at H
    simpa [pairAllowed,extendWeight,hi] using H
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro i
    rw [degreeIn_bits hn i.isLt hs]
    simpa [pairAllowed,extendWeight,i.isLt] using h i.val i.isLt

lemma bit_mono {S T : Selection} (h : S⊆T) (e : ℕ) :
    bit S e ≤ bit T e := by
  unfold bit
  by_cases hS : e∈S
  · simp [hS,h hS]
  · simp [hS]

lemma pairAllowed_convex (w l r : ℕ) :
    orderConvex (pairAllowed w l r) := by
  intro A B C hAB hBC hA hC
  unfold pairAllowed at *
  have a1 := bit_mono hAB l
  have a2 := bit_mono hAB r
  have b1 := bit_mono hBC l
  have b2 := bit_mono hBC r
  omega

theorem naturalCycle_convex (n : ℕ) (w : ℕ→ℕ) :
    orderConvex (naturalCycle n w) := by
  intro A B C hAB hBC hA hC
  exact ⟨hBC.trans hC.1,fun i hi => pairAllowed_convex (w i) (prev n i) i A B C hAB hBC (hA.2 i hi) (hC.2 i hi)⟩

theorem weight_bound (n : ℕ) (w : ℕ→ℕ) {S : Selection} (h : naturalCycle n w S)
    {i : ℕ} (hi : i<n) : w i ≤ 3 := by
  have h' := h.2 i hi
  unfold pairAllowed bit at h'
  split at h' <;> split at h' <;> omega

lemma pair_zero (l r : ℕ) (S : Selection) :
    pairAllowed 0 l r S ↔ l∉S ∧ r∉S := by
  unfold pairAllowed bit
  by_cases h1 : l∈S <;> by_cases h2 : r∈S <;> simp [h1,h2]

lemma pair_one (l r : ℕ) (S : Selection) :
    pairAllowed 1 l r S ↔ ¬(l∈S ∧ r∈S) := by
  unfold pairAllowed bit
  by_cases h1 : l∈S <;> by_cases h2 : r∈S <;> simp [h1,h2]

lemma pair_two (l r : ℕ) (S : Selection) :
    pairAllowed 2 l r S ↔ l∈S ∨ r∈S := by
  unfold pairAllowed bit
  by_cases h1 : l∈S <;> by_cases h2 : r∈S <;> simp [h1,h2]

lemma pair_three (l r : ℕ) (S : Selection) :
    pairAllowed 3 l r S ↔ l∈S ∧ r∈S := by
  unfold pairAllowed bit
  by_cases h1 : l∈S <;> by_cases h2 : r∈S <;> simp [h1,h2]

end CycleGranular

