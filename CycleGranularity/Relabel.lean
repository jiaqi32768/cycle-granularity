module
public import CycleGranularity.Core

@[expose] public section
open scoped BigOperators
namespace CycleGranular

/-- Adjacent-label change in an exterior basis. -/
def adjacent (k : ℕ) : ℕ ≃ ℕ := Equiv.swap k (k+1)

def relabel (k : ℕ) (S : Selection) : Selection :=
  S.map (adjacent k).toEmbedding

noncomputable def relabelSign (k : ℕ) (S : Selection) : ℂ :=
  if k ∈ S ∧ k+1 ∈ S then -1 else 1

noncomputable def relabelFun (k : ℕ) (f : Cochain) : Cochain :=
  fun S => relabelSign k S * f (relabel k S)

lemma adjacent_apply (k x : ℕ) :
    adjacent k x = if x=k then k+1 else if x=k+1 then k else x := by
  unfold adjacent
  rw [Equiv.swap_apply_def]

lemma adjacent_invol (k x : ℕ) : adjacent k (adjacent k x) = x :=
  Equiv.swap_apply_self _ _ _

lemma relabel_invol (k : ℕ) (S : Selection) : relabel k (relabel k S) = S := by
  unfold relabel
  rw [Finset.map_map]
  have h : (adjacent k).toEmbedding.trans (adjacent k).toEmbedding = Function.Embedding.refl ℕ := by
    ext x
    exact adjacent_invol k x
  rw [h,Finset.map_refl]

lemma mem_relabel (k a : ℕ) (S : Selection) :
    a ∈ relabel k S ↔ adjacent k a ∈ S := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
    simpa [adjacent_invol] using hb
  · intro h
    exact Finset.mem_map.mpr ⟨adjacent k a,h,adjacent_invol k a⟩

lemma relabel_card (k : ℕ) (S : Selection) : (relabel k S).card = S.card := by
  simp [relabel]

lemma relabel_erase (k e : ℕ) (S : Selection) :
    relabel k (S.erase e) = (relabel k S).erase (adjacent k e) := by
  ext x
  simp only [mem_relabel,Finset.mem_erase]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h2⟩
    intro h
    apply h1
    rw [h,adjacent_invol]
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h2⟩
    intro h
    apply h1
    rw [← h,adjacent_invol]

lemma relabel_sign_same (k : ℕ) (S : Selection) :
    relabelSign k (relabel k S) = relabelSign k S := by
  simp [relabelSign,mem_relabel,adjacent_apply,and_comm]

lemma relabelSign_square (k : ℕ) (S : Selection) :
    relabelSign k S * relabelSign k S = 1 := by
  simp [relabelSign]
  split <;> norm_num

lemma relabelFun_invol (k : ℕ) (f : Cochain) :
    relabelFun k (relabelFun k f) = f := by
  funext S
  simp only [relabelFun,relabel_sign_same,relabel_invol]
  rw [← mul_assoc,relabelSign_square,one_mul]

/-- The only pair whose relative order is reversed by adjacent swapping is the swapped pair. -/
lemma adjacent_lt (k a e : ℕ) (hae : a ≠ e)
    (h : ¬(a=k ∧ e=k+1) ∧ ¬(a=k+1 ∧ e=k)) :
    adjacent k a < adjacent k e ↔ a < e := by
  simp only [adjacent_apply]
  split_ifs <;> omega

/-- For an incoming deletion, the change of incidence sign equals
    the ratio of exterior orientation signs before and after deletion. -/
lemma relabel_incidence (k e : ℕ) (S : Selection) (he : e ∈ S) :
    signAdd S e * relabelSign k (S.erase e) =
      relabelSign k S * signAdd (relabel k S) (adjacent k e) := by
  classical
  let B := S.filter (fun a => adjacent k a < adjacent k e)
  have filtermap : (relabel k S).filter (· < adjacent k e) = relabel k B := by
    ext x
    simp [mem_relabel,B,adjacent_invol]
  have cardmap : ((relabel k S).filter (· < adjacent k e)).card = B.card := by
    rw [filtermap,relabel_card]
  unfold signAdd
  rw [cardmap]
  -- Three cases: deleting the lower swapped edge, the upper swapped edge, or an unaffected edge.
  by_cases h1 : e=k
  · subst e
    have eqB : B = if k+1 ∈ S then insert (k+1) (S.filter (· < k)) else S.filter (· < k) := by
      ext a
      by_cases hm : k+1 ∈ S <;> simp only [hm,if_true,if_false,B,Finset.mem_filter,Finset.mem_insert]
      all_goals simp only [adjacent_apply]; split_ifs <;> grind
    rw [eqB]
    by_cases hm : k+1 ∈ S
    · have hnot : k+1 ∉ S.filter (· < k) := by simp
      simp [hm,Finset.card_insert_of_notMem hnot,relabelSign,he,pow_succ]
    · simp [hm,relabelSign]
  · by_cases h2 : e=k+1
    · subst e
      have eqB : B = (S.filter (· < k+1)).erase k := by
        ext a
        simp only [B,Finset.mem_filter,Finset.mem_erase,adjacent_apply]
        split_ifs <;> grind
      rw [eqB]
      by_cases hm : k ∈ S
      · have hk : k ∈ S.filter (· < k+1) := by simp [hm]
        have hcard := Finset.card_erase_add_one hk
        simp only [relabelSign,Finset.mem_erase,hm,he]
        simp
        simp only [Nat.lt_succ_iff] at hcard ⊢
        rw [← hcard,pow_succ]
        ring
      · have hk : k ∉ S.filter (· < k+1) := by simp [hm]
        simp [Finset.erase_eq_of_notMem hk,relabelSign,hm]
    · have eqB : B = S.filter (· < e) := by
        ext a
        simp only [B,Finset.mem_filter]
        constructor
        · rintro ⟨ha,hh⟩
          have hne : a ≠ e := by intro h; subst a; omega
          exact ⟨ha,(adjacent_lt k a e hne (by omega)).mp hh⟩
        · rintro ⟨ha,hh⟩
          exact ⟨ha,(adjacent_lt k a e (by omega) (by omega)).mpr hh⟩
      rw [eqB]
      have same : relabelSign k (S.erase e) = relabelSign k S := by
        simp [relabelSign,Finset.mem_erase,h1,h2,Ne.symm h1,Ne.symm h2]
      rw [same,mul_comm]

end CycleGranular

