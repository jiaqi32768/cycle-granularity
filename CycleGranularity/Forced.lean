module
public import CycleGranularity.CubeBasics

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def forcedAllowed (F : Selection) (ok : Selection → Prop) (S : Selection) : Prop :=
  F ⊆ S ∧ ok (S \ F)

noncomputable def forcedSign (F S : Selection) : ℂ :=
  ∏ e ∈ S, signAdd F e

noncomputable def forcedLift (F : Selection) (f : Cochain) : Cochain :=
  fun S => if F ⊆ S then forcedSign F (S \ F) * f (S \ F) else 0

noncomputable def forcedDrop (F : Selection) (f : Cochain) : Cochain :=
  fun S => if Disjoint F S then forcedSign F S * f (F ∪ S) else 0

private lemma sign_sq (F : Selection) (e : ℕ) : signAdd F e * signAdd F e = 1 := by
  unfold signAdd
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma forcedSign_sq (F S : Selection) : forcedSign F S * forcedSign F S = 1 := by
  unfold forcedSign
  rw [← Finset.prod_mul_distrib]
  simp [sign_sq]

private lemma forcedSign_erase (F S : Selection) (e : ℕ) (he : e ∈ S) :
    forcedSign F S = signAdd F e * forcedSign F (S.erase e) := by
  unfold forcedSign
  rw [← Finset.mul_prod_erase S _ he]

private lemma sign_union {F S : Selection} (h : Disjoint F S) (e : ℕ) :
    signAdd (F ∪ S) e = signAdd F e * signAdd S e := by
  classical
  have hh : Disjoint (F.filter (· < e)) (S.filter (· < e)) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp [signAdd,Finset.filter_union,Finset.card_union_of_disjoint hh,pow_add]

theorem forcedLift_graded {F : Selection} {ok : Selection → Prop} {j : ℤ}
    {f : Cochain} (hf : graded ok j f) :
    graded (forcedAllowed F ok) (j + F.card) (forcedLift F f) := by
  classical
  intro S hs
  by_cases h : F ⊆ S
  · have hc := Finset.card_sdiff_add_card_eq_card h
    have hh : ¬(ok (S \ F) ∧ ((S \ F).card : ℤ) = j) := by
      rintro ⟨ho,hj⟩
      apply hs
      exact ⟨⟨h,ho⟩,by omega⟩
    simp [forcedLift,h,hf _ hh]
  · simp [forcedLift,h]

theorem forcedDrop_graded {F : Selection} {ok : Selection → Prop} {j : ℤ}
    {f : Cochain} (hf : graded (forcedAllowed F ok) (j + F.card) f) :
    graded ok j (forcedDrop F f) := by
  classical
  intro S hs
  by_cases h : Disjoint F S
  · have hc := Finset.card_union_of_disjoint h
    have hh : ¬(forcedAllowed F ok (F ∪ S) ∧ ((F ∪ S).card : ℤ) = j+F.card) := by
      rintro ⟨ho,hj⟩
      apply hs
      rw [forcedAllowed,Finset.union_sdiff_cancel_left h] at ho
      exact ⟨ho.2,by omega⟩
    simp [forcedDrop,h,hf _ hh]
  · simp [forcedDrop,h]

theorem forcedDrop_lift {F : Selection} {ok : Selection → Prop}
    (free : ∀ S, ok S → Disjoint F S) {j : ℤ} {f : Cochain}
    (hf : graded ok j f) : forcedDrop F (forcedLift F f) = f := by
  classical
  funext S
  by_cases h : Disjoint F S
  · simp [forcedDrop,forcedLift,h,Finset.union_sdiff_cancel_left h,
      Finset.subset_union_left,←mul_assoc,forcedSign_sq]
  · have hz := hf S (fun hh => h (free _ hh.1))
    simp [forcedDrop,h,hz]

theorem forcedLift_drop {F : Selection} {ok : Selection → Prop}
    {j : ℤ} {f : Cochain} (hf : graded (forcedAllowed F ok) (j+F.card) f) :
    forcedLift F (forcedDrop F f) = f := by
  classical
  funext S
  by_cases h : F ⊆ S
  · have hd : Disjoint F (S \ F) := Finset.disjoint_sdiff
    have hu : F ∪ (S \ F) = S := by
      rw [Finset.union_comm,Finset.sdiff_union_of_subset h]
    simp [forcedLift,forcedDrop,h,hd,hu,←mul_assoc,forcedSign_sq]
  · have hz := hf S (fun hh => h hh.1.1)
    simp [forcedLift,h,hz]

theorem forcedLift_diff {F : Selection} {ok : Selection → Prop} (f : Cochain) :
    diff (forcedAllowed F ok) (forcedLift F f) = forcedLift F (diff ok f) := by
  classical
  funext S
  by_cases h : forcedAllowed F ok S
  · obtain ⟨hF,ho⟩ := h
    let T := S \ F
    have hdis : Disjoint F T := Finset.disjoint_sdiff
    have hset : S = F ∪ T := by
      change S = F ∪ (S \ F)
      rw [Finset.union_comm, Finset.sdiff_union_of_subset hF]
    simp only [diff, forcedAllowed, hF, ho, and_self, if_true, forcedLift]
    change (∑ e ∈ S, signAdd S e * (if F ⊆ S.erase e then
      forcedSign F (S.erase e \ F) * f (S.erase e \ F) else 0)) =
      forcedSign F T * ∑ e ∈ T, signAdd T e * f (T.erase e)
    rw [hset, Finset.sum_union hdis, Finset.mul_sum]
    have hzero : (∑ e ∈ F, signAdd (F∪T) e * (if F ⊆ (F∪T).erase e then
      forcedSign F ((F∪T).erase e \ F) * f ((F∪T).erase e \ F) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have he' : ¬F ⊆ (F∪T).erase e := by
        intro H
        exact Finset.notMem_erase e _ (H he)
      simp [he']
    rw [hzero,zero_add]
    apply Finset.sum_congr rfl
    intro e he
    have hn : e ∉ F := fun hh => (Finset.disjoint_left.mp hdis hh he)
    have hsub : F ⊆ (F∪T).erase e := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ ha), Finset.mem_union_left _ ha⟩
    have hdif : (F∪T).erase e \ F = T.erase e := by
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
      constructor
      · rintro ⟨⟨ha,haF|haT⟩,hna⟩
        · contradiction
        · exact ⟨ha,haT⟩
      · rintro ⟨ha,haT⟩
        exact ⟨⟨ha,Or.inr haT⟩,fun hh => Finset.disjoint_left.mp hdis hh haT⟩
    rw [if_pos hsub, hdif, sign_union hdis, forcedSign_erase F T e he]
    ring
  · by_cases hF : F ⊆ S
    · have ho : ¬ok (S \ F) := fun hh => h ⟨hF,hh⟩
      simp [diff,h,forcedLift,hF,ho]
    · simp [diff,h,forcedLift,hF]

theorem forced_exact_iff {F : Selection} {ok : Selection → Prop}
    (free : ∀ S, ok S → Disjoint F S) (j : ℤ) :
    exactAt ok j ↔ exactAt (forcedAllowed F ok) (j+F.card) := by
  constructor
  · intro h f hf hdf
    have hg := forcedDrop_graded hf
    have hzL : forcedLift F (diff ok (forcedDrop F f)) = 0 := by
      rw [← forcedLift_diff, forcedLift_drop hf, hdf]
    have hz : diff ok (forcedDrop F f) = 0 := by
      rw [← forcedDrop_lift free (diff_graded hg), hzL]
      funext S
      simp [forcedDrop]
    obtain ⟨g,hg',hdg⟩ := h _ hg hz
    refine ⟨forcedLift F g, ?_, ?_⟩
    · have hshift : j - 1 + (F.card : ℤ) = j+F.card-1 := by ring
      simpa only [hshift] using forcedLift_graded (F := F) hg'
    · rw [forcedLift_diff,hdg,forcedLift_drop hf]
  · intro h f hf hdf
    have hz : diff (forcedAllowed F ok) (forcedLift F f) = 0 := by
      rw [forcedLift_diff,hdf]
      funext S
      simp [forcedLift]
    obtain ⟨g,hg,hdg⟩ := h _ (forcedLift_graded hf) hz
    have hshift : j+ (F.card : ℤ)-1 = j-1+F.card := by ring
    rw [hshift] at hg
    have hh := forcedDrop_graded hg
    refine ⟨forcedDrop F g,hh,?_⟩
    have hL : forcedLift F (diff ok (forcedDrop F g)) = forcedLift F f := by
      rw [← forcedLift_diff, forcedLift_drop hg, hdg]
    calc
      diff ok (forcedDrop F g) = forcedDrop F (forcedLift F (diff ok (forcedDrop F g))) :=
        (forcedDrop_lift free (diff_graded hh)).symm
      _ = f := by rw [hL, forcedDrop_lift free hf]

theorem forced_granular_iff {F : Selection} {ok : Selection → Prop}
    (free : ∀ S, ok S → Disjoint F S) :
    granular ok ↔ granular (forcedAllowed F ok) := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j+F.card, ?_⟩
    intro i hi
    have he : i-F.card ≠ j := by omega
    have h := (forced_exact_iff free (i-F.card)).mp (hj _ he)
    simpa only [sub_add_cancel] using h
  · rintro ⟨j,hj⟩
    refine ⟨j-F.card, ?_⟩
    intro i hi
    apply (forced_exact_iff free i).mpr
    apply hj
    omega

end CycleGranular
