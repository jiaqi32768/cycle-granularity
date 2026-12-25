module
public import CycleGranularity.SplitCycle
public import CycleGranularity.ArbitraryExpansion

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def splitQ (n : ℕ) (w : ℕ→ℕ) (i : ℕ) (S : Selection) : Prop :=
  splitOutside n w i S ∧
  skip (splitSlot n i) (prev n i) ∉ S ∧ skip (splitSlot n i) i ∉ S

lemma splitFamily_equiv {n i : ℕ} (hn : 3≤n) (hi : i<n)
    (w : ℕ→ℕ) (h2 : w i=2) (S : Selection) :
    naturalCycle (n+1) (splitWeight n w i) S ↔
      expandedAt (splitSlot n i) (imageFamily (naturalCycle n w) (skipEmb (splitSlot n i)))
        (splitQ n w i) S := by
  classical
  let h := splitSlot n i
  let l := skip h (prev n i)
  let r := skip h i
  rw [splitWeight_pair_equiv hn hi, pair_one,pair_one]
  unfold expandedAt
  by_cases hs : h∈S
  · simp only [show splitSlot n i∈S from hs,if_true]
    have hl : l≠h := skip_ne _ _
    have hr : r≠h := skip_ne _ _
    have hlt : h < n+1 := by have := splitSlot_le hi; omega
    have sub : S.erase h ⊆ (Finset.range (n+1)).erase h ↔ S ⊆ Finset.range (n+1) := by
      constructor
      · intro H e he
        by_cases E : e=h
        · simpa [E] using Finset.mem_range.mpr hlt
        · exact Finset.mem_of_mem_erase (H (Finset.mem_erase.mpr ⟨E,he⟩))
      · intro H e he
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1,H (Finset.mem_of_mem_erase he)⟩
    unfold splitQ splitOutside
    rw [show S.erase (splitSlot n i) ⊆ (Finset.range (n+1)).erase (splitSlot n i) ↔ S ⊆ Finset.range (n+1) from sub, otherRules_erase_h]
    simp [show skip (splitSlot n i) (prev n i) ≠ splitSlot n i from hl,
      show skip (splitSlot n i) i ≠ splitSlot n i from hr]
    tauto
  · simp only [show splitSlot n i∉S from hs,if_false]
    rw [image_old_split w hi h2]
    have sub : S ⊆ (Finset.range (n+1)).erase h ↔ S ⊆ Finset.range (n+1) := by
      constructor
      · intro H e he
        exact Finset.mem_of_mem_erase (H he)
      · intro H e he
        exact Finset.mem_erase.mpr ⟨fun E => hs (E ▸ he),H he⟩
    unfold splitQ splitOutside
    simp only [hs, and_false,false_and,not_false_eq_true,and_true]
    rw [show S⊆(Finset.range (n+1)).erase (splitSlot n i) ↔ S⊆Finset.range (n+1) from sub]
    tauto

theorem split_granular_iff {n i : ℕ} (hn : 3≤n) (hi : i<n)
    (w : ℕ→ℕ) (h2 : w i=2) :
    granular (naturalCycle n w) ↔ granular (naturalCycle (n+1) (splitWeight n w i)) := by
  classical
  let old := imageFamily (naturalCycle n w) (skipEmb (splitSlot n i))
  let q := splitQ n w i
  let h := splitSlot n i
  have eqFam : expandedAt h old q = naturalCycle (n+1) (splitWeight n w i) :=
    funext fun S => propext (splitFamily_equiv hn hi w h2 S).symm
  have old0 : ∀ S, old S → h∉S := by
    intro S H
    have H' := (image_old_split w hi h2 S).mp H
    intro hm
    have H'' := H'.1.1 hm
    exact (Finset.mem_erase.mp H'').1 rfl
  have qo0 : ∀ S, q S → h∉S := by
    intro S H hm
    exact (Finset.mem_erase.mp (H.1.1 hm)).1 rfl
  have disj : ∀ S, q S → ¬old S := by
    intro S H1 H2
    rcases ((image_old_split w hi h2 S).mp H2).2 with H|H
    · exact H1.2.1 H
    · exact H1.2.2 H
  have noUp : ∀ S e, q S → e∈S → ¬old (S.erase e) := by
    intro S e H he H'
    rcases ((image_old_split w hi h2 (S.erase e)).mp H').2 with H1|H2
    · exact H.2.1 (Finset.mem_of_mem_erase H1)
    · exact H.2.2 (Finset.mem_of_mem_erase H2)
  have sq : ∀ j f, graded (expandedAt h old q) j f →
      diff (expandedAt h old q) (diff (expandedAt h old q) f)=0 := by
    rw [eqFam]
    intro j f hf
    exact square_zero (naturalCycle_convex _ _) hf
  calc
    granular (naturalCycle n w) ↔ granular old :=
      monotone_relabel_granular _ _ (skip_strict _)
    _ ↔ granular (expandedAt h old q) :=
      expand_granular_iffAt old0 qo0 disj noUp sq
    _ ↔ granular (naturalCycle (n+1) (splitWeight n w i)) := by rw [eqFam]

def twos (n : ℕ) (w : ℕ→ℕ) : Selection := (Finset.range n).filter (fun i => w i=2)

lemma twos_split {n i : ℕ} (hi : i<n) (w : ℕ→ℕ) :
    twos (n+1) (splitWeight n w i) =
      ((twos n w).erase i).map (skipEmb (splitSlot n i)) := by
  classical
  ext j
  simp only [twos,Finset.mem_filter,Finset.mem_range,Finset.mem_map,Finset.mem_erase]
  constructor
  · rintro ⟨hj,hw⟩
    by_cases hz : i=0
    · subst i
      have jz : j≠0 := by intro H; subst j; simp [splitWeight] at hw
      have jn : j≠n := by intro H; subst j; simp [splitWeight] at hw
      refine ⟨j,⟨jz,by omega,?_⟩,?_⟩
      · simpa [splitWeight,jz,jn] using hw
      · simp [skipEmb,splitSlot,skip,show j<n by omega]
    · by_cases jl : j<i
      · refine ⟨j,⟨by omega,by omega,?_⟩,?_⟩
        · simpa [splitWeight,hz,jl] using hw
        · simp [skipEmb,splitSlot,skip,hz,jl]
      · have jh : ¬j≤i+1 := by
          intro H
          simp [splitWeight,hz,jl,H] at hw
        refine ⟨j-1,⟨by omega,by omega,?_⟩,?_⟩
        · simpa [splitWeight,hz,jl,jh] using hw
        · simp [skipEmb,splitSlot,skip,hz,show ¬j-1<i by omega,show j-1+1=j by omega]
  · rintro ⟨k,⟨hki,hk,hw⟩,rfl⟩
    by_cases hz : i=0
    · subst i
      simp [skipEmb,splitSlot,skip,hk,splitWeight,hki,show k≠n by omega,hw,show k<n+1 by omega]
    · by_cases kl : k<i
      · simp [skipEmb,splitSlot,skip,hz,kl,splitWeight,hw,show k<n+1 by omega]
      · simp [skipEmb,splitSlot,skip,hz,kl,splitWeight,hw,show ¬k+1<i by omega,
          show ¬k+1≤i+1 by omega,show k+1<n+1 by omega]

end CycleGranular

