module
public import CycleGranularity.CubeBasics

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def imageFamily (ok : Selection → Prop) (F : ℕ ↪ ℕ) (T : Selection) : Prop :=
  ∃ S, ok S ∧ S.map F = T

noncomputable def pullC (F : ℕ ↪ ℕ) (g : Cochain) : Cochain :=
  fun S => g (S.map F)

noncomputable def pushC (ok : Selection → Prop) (F : ℕ ↪ ℕ) (f : Cochain) : Cochain :=
  fun T => by
    classical
    exact if imageFamily ok F T then f (T.preimage F F.injective.injOn) else 0

lemma imageFamily_map {ok : Selection → Prop} {F : ℕ ↪ ℕ} {S : Selection} :
    imageFamily ok F (S.map F) ↔ ok S := by
  constructor
  · rintro ⟨T,hT,H⟩
    exact Finset.map_injective F H ▸ hT
  · intro h
    exact ⟨S,h,rfl⟩

lemma sign_map (F : ℕ ↪ ℕ) (hF : StrictMono F) (S : Selection) (a : ℕ) :
    signAdd (S.map F) (F a) = signAdd S a := by
  classical
  have h : (S.map F).filter (· < F a) = (S.filter (· < a)).map F := by
    rw [Finset.filter_map]
    congr 1
    ext x
    simp [Function.comp_apply,hF.lt_iff_lt]
  simp [signAdd,h]

lemma push_map {ok : Selection → Prop} {F : ℕ ↪ ℕ} {j : ℤ} {f : Cochain}
    (hf : graded ok j f) (S : Selection) :
    pushC ok F f (S.map F) = f S := by
  classical
  by_cases h : ok S
  · simp [pushC,imageFamily_map,h]
  · have z : f S = 0 := hf S (fun H => h H.1)
    simp [pushC,imageFamily_map,h,z]

theorem monotone_relabel_exact (ok : Selection → Prop) (F : ℕ ↪ ℕ)
    (hF : StrictMono F) (j : ℤ) :
    exactAt ok j ↔ exactAt (imageFamily ok F) j := by
  classical
  apply exactAt_transport (F:=pushC ok F) (G:=pullC F)
  · intro k f hf T hT
    by_cases h : imageFamily ok F T
    · obtain ⟨S,hs,rfl⟩ := h
      rw [push_map hf]
      apply hf
      intro hs'
      exact hT ⟨⟨S,hs,rfl⟩,by simpa using hs'.2⟩
    · simp [pushC,h]
  · intro k f hf S hS
    apply hf
    intro H
    exact hS ⟨imageFamily_map.mp H.1,by simpa using H.2⟩
  · intro k f hf
    funext S
    exact push_map hf S
  · intro k f hf
    funext T
    by_cases h : imageFamily ok F T
    · obtain ⟨S,hs,rfl⟩ := h
      simp [pushC,pullC,imageFamily_map,hs]
    · simp [pushC,h,hf T (fun H => h H.1)]
  · intro k f hf
    funext T
    by_cases h : imageFamily ok F T
    · obtain ⟨S,hs,rfl⟩ := h
      rw [push_map (diff_graded hf)]
      simp only [diff,imageFamily_map,hs,if_true]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro a ha
      rw [sign_map F hF,← Finset.map_erase,push_map hf]
    · simp [diff,pushC,h]
  · intro k f hf
    funext S
    by_cases h : ok S
    · simp only [diff,pullC,imageFamily_map,h,if_true]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro a ha
      rw [sign_map F hF,← Finset.map_erase]
    · simp [diff,pullC,imageFamily_map,h]
  · funext T
    by_cases h : imageFamily ok F T <;> simp [pushC,h]
  · rfl

theorem monotone_relabel_granular (ok : Selection → Prop) (F : ℕ ↪ ℕ)
    (hF : StrictMono F) :
    granular ok ↔ granular (imageFamily ok F) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,fun i hi => (monotone_relabel_exact ok F hF i).mp (hj i hi)⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,fun i hi => (monotone_relabel_exact ok F hF i).mpr (hj i hi)⟩

end CycleGranular

