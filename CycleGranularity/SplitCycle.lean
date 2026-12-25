module
public import CycleGranularity.NaturalCycle

@[expose] public section
open scoped BigOperators
namespace CycleGranular

/-- Insert a new edge coordinate at slot h. -/
def skip (h e : ℕ) : ℕ := if e<h then e else e+1

lemma skip_strict (h : ℕ) : StrictMono (skip h) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

def skipEmb (h : ℕ) : ℕ ↪ ℕ := ⟨skip h,(skip_strict h).injective⟩

lemma skip_ne (h e : ℕ) : skip h e ≠ h := by unfold skip; split <;> omega

lemma skip_preimage (h e : ℕ) (he : e≠h) :
    skip h (if e<h then e else e-1) = e := by
  unfold skip
  split_ifs <;> omega

lemma skip_range {h n : ℕ} (hh : h≤n) :
    (Finset.range n).map (skipEmb h) = (Finset.range (n+1)).erase h := by
  ext e
  simp only [Finset.mem_map,Finset.mem_range,Finset.mem_erase]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change skip h a ≠ h ∧ skip h a<n+1
    refine ⟨skip_ne _ _,?_⟩
    unfold skip; split <;> omega
  · rintro ⟨hne,hlt⟩
    refine ⟨if e<h then e else e-1, ?_, skip_preimage h e hne⟩
    split <;> omega

lemma bit_map (F : ℕ ↪ ℕ) (S : Selection) (e : ℕ) :
    bit (S.map F) (F e) = bit S e := by
  simp [bit]

def splitSlot (n i : ℕ) := if i=0 then n else i

def splitWeight (n : ℕ) (w : ℕ→ℕ) (i j : ℕ) : ℕ :=
  if i=0 then
    if j=0 ∨ j=n then 1 else w j
  else
    if j<i then w j else if j≤i+1 then 1 else w (j-1)

def otherRules (n : ℕ) (w : ℕ→ℕ) (i : ℕ) (S : Selection) : Prop :=
  ∀ j<n, j≠i →
    pairAllowed (w j)
      (skip (splitSlot n i) (prev n j)) (skip (splitSlot n i) j) S

def splitOutside (n : ℕ) (w : ℕ→ℕ) (i : ℕ) (S : Selection) : Prop :=
   S⊆(Finset.range (n+1)).erase (splitSlot n i) ∧ otherRules n w i S

lemma splitSlot_le {n i : ℕ} (hi : i<n) : splitSlot n i ≤ n := by
  unfold splitSlot; split <;> omega

lemma otherRules_erase_h {n : ℕ} {w : ℕ→ℕ} {i : ℕ} (S : Selection) :
    otherRules n w i (S.erase (splitSlot n i)) ↔ otherRules n w i S := by
  unfold otherRules pairAllowed bit
  simp only [Finset.mem_erase]
  have H (e : ℕ) : skip (splitSlot n i) e ≠ splitSlot n i := skip_ne _ _
  simp only [H,ne_eq,not_false_eq_true,true_and]

lemma image_old_split {n : ℕ} (w : ℕ→ℕ) {i : ℕ} (hi : i<n)
    (h2 : w i=2) (S : Selection) :
    imageFamily (naturalCycle n w) (skipEmb (splitSlot n i)) S ↔
      splitOutside n w i S ∧
      (skip (splitSlot n i) (prev n i) ∈ S ∨ skip (splitSlot n i) i ∈ S) := by
  classical
  constructor
  · rintro ⟨T,hT,rfl⟩
    have hsubset : T.map (skipEmb (splitSlot n i)) ⊆
        (Finset.range (n+1)).erase (splitSlot n i) := by
      rw [← skip_range (splitSlot_le hi)]
      exact Finset.map_subset_map.mpr hT.1
    refine ⟨⟨hsubset,?_⟩,?_⟩
    · intro j hj hji
      change pairAllowed (w j) ((skipEmb (splitSlot n i)) (prev n j)) ((skipEmb (splitSlot n i)) j) (T.map (skipEmb (splitSlot n i)))
      simpa only [pairAllowed,bit_map] using hT.2 j hj
    · have H := hT.2 i hi
      rw [h2,pair_two] at H
      simpa [skipEmb] using H
  · rintro ⟨⟨hs,hother⟩,hlocal⟩
    let F := skipEmb (splitSlot n i)
    let T := S.preimage F F.injective.injOn
    have hmap : T.map F=S := by
      ext e
      constructor
      · rintro h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_preimage.mp hx
      · intro he
        have h' := hs he
        simp only [Finset.mem_erase,Finset.mem_range] at h'
        refine Finset.mem_map.mpr ⟨if e<splitSlot n i then e else e-1,?_ ,skip_preimage _ _ h'.1⟩
        apply Finset.mem_preimage.mpr
        change skip (splitSlot n i) _ ∈ S
        rw [skip_preimage _ _ h'.1]
        exact he
    refine ⟨T,⟨?_,?_⟩,hmap⟩
    · rw [← skip_range (splitSlot_le hi),← hmap] at hs
      exact Finset.map_subset_map.mp hs
    · intro j hj
      by_cases hji : j=i
      · subst j
        rw [h2,pair_two]
        rw [← hmap] at hlocal
        simpa [F,skipEmb] using hlocal
      · have H := hother j hj hji
        rw [← hmap] at H
        change pairAllowed (w j) (F (prev n j)) (F j) (T.map F) at H
        simpa only [pairAllowed,bit_map] using H

lemma splitWeight_pair_equiv {n i : ℕ} (hn : 3≤n) (hi : i<n)
    (w : ℕ→ℕ) (S : Selection) :
    naturalCycle (n+1) (splitWeight n w i) S ↔
      S ⊆ Finset.range (n+1) ∧ otherRules n w i S ∧
      pairAllowed 1 (skip (splitSlot n i) (prev n i)) (splitSlot n i) S ∧
      pairAllowed 1 (splitSlot n i) (skip (splitSlot n i) i) S := by
  -- Seam subdivision and ordinary insertion are just index arithmetic.
  constructor
  · rintro ⟨hs,H⟩
    refine ⟨hs,?_,?_,?_⟩
    · intro j hj hji
      by_cases hz : i=0
      · subst i
        have hh := H j (by omega)
        have js : j-1<n := by omega
        simpa [splitWeight,splitSlot,hji,show j≠n by omega,prev,skip,
          show j<n from hj,show j-1<n by omega,
          show j≠0 from hji] using hh
      · by_cases Hji : j<i
        · have hh := H j (by omega)
          by_cases jz : j=0
          · subst j
            simpa [splitWeight,splitSlot,hz,Hji,prev,skip,
              show ¬n-1<i by omega,show n-1+1=n by omega] using hh
          · simpa [splitWeight,splitSlot,hz,Hji,prev,skip,jz,show j-1<i by omega] using hh
        · have hh := H (j+1) (by omega)
          simpa [splitWeight,splitSlot,hz,prev,skip,show ¬j+1<i by omega,
            show ¬j+1≤i+1 by omega,show ¬j-1<i by omega,
            show ¬j<i by omega,show j≠0 by omega,show j-1+1=j by omega] using hh
    · by_cases hz : i=0
      · subst i
        have hh := H n (by omega)
        simpa [splitWeight,splitSlot,prev,skip,show n≠0 by omega,
          show n-1<n by omega] using hh
      · have hh := H i (by omega)
        simpa [splitWeight,splitSlot,hz,prev,skip,
          show i-1<i by omega] using hh
    · by_cases hz : i=0
      · subst i
        have hh := H 0 (by omega)
        simpa [splitWeight,splitSlot,prev,skip,show 0<n by omega] using hh
      · have hh := H (i+1) (by omega)
        simpa [splitWeight,splitSlot,hz,prev,skip] using hh
  · rintro ⟨hs,H,HL,HR⟩
    refine ⟨hs,?_⟩
    intro j hj
    by_cases hz : i=0
    · subst i
      by_cases j0 : j=0
      · subst j
        simpa [splitWeight,splitSlot,prev,skip,show 0<n by omega] using HR
      · by_cases jn : j=n
        · subst j
          simpa [splitWeight,splitSlot,prev,skip,show n≠0 by omega,
            show n-1<n by omega] using HL
        · have hh := H j (by omega) j0
          simpa [splitWeight,splitSlot,j0,jn,prev,skip,show j<n by omega,
            show j-1<n by omega] using hh
    · by_cases ji : j=i
      · subst j
        simpa [splitWeight,splitSlot,hz,prev,skip,show i-1<i by omega] using HL
      · by_cases ji1 : j=i+1
        · subst j
          simpa [splitWeight,splitSlot,hz,prev,skip] using HR
        · by_cases jl : j<i
          · have hh := H j (by omega) ji
            by_cases j0 : j=0
            · subst j
              simpa [splitWeight,splitSlot,hz,jl,prev,skip,show ¬n-1<i by omega,show n-1+1=n by omega] using hh
            · simpa [splitWeight,splitSlot,hz,jl,prev,skip,j0,show j-1<i by omega] using hh
          · have hh := H (j-1) (by omega) (by omega)
            simpa [splitWeight,splitSlot,hz,jl,show ¬j≤i+1 by omega,
              prev,skip,show j≠0 by omega,show j-1≠0 by omega,
              show ¬j-1-1<i by omega,show ¬j-1<i by omega,
              show j-1+1=j by omega,show j-1-1+1=j-1 by omega] using hh

end CycleGranular

