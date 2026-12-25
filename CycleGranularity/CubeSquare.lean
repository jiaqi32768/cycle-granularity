module
public import CycleGranularity.CubeBasics

@[expose] public section
open scoped BigOperators
namespace CycleGranular

lemma filter_erase_lt (S : Selection) (e a : ℕ) :
    (S.erase e).filter (· < a) = (S.filter (· < a)).erase e := by
  ext t
  simp [and_assoc,and_comm,and_left_comm]

lemma signs_anticommute {S : Selection} {e a : ℕ}
    (he : e ∈ S) (ha : a ∈ S) (hne : e ≠ a) :
    signAdd S e * signAdd (S.erase e) a =
      -(signAdd S a * signAdd (S.erase a) e) := by
  classical
  wlog hlt : e < a generalizing e a
  · have h' := this ha he hne.symm (by omega)
    rw [h',neg_neg]
  have hm : e ∈ S.filter (· < a) := by simp [he,hlt]
  have hn : a ∉ S.filter (· < e) := by simp [Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
  have hc := Finset.card_erase_add_one hm
  have heq : (S.filter (· < e)).erase a = S.filter (· < e) :=
    Finset.erase_eq_of_notMem hn
  unfold signAdd
  rw [filter_erase_lt,filter_erase_lt,heq,← hc,pow_succ]
  ring

/-- Order convexity needed for the induced signed incidence complex:
    every subset between two admissible sets is admissible. -/
def orderConvex (ok : Selection → Prop) : Prop :=
  ∀ A B C, A ⊆ B → B ⊆ C → ok A → ok C → ok B

theorem square_zero {ok : Selection → Prop} (hc : orderConvex ok)
    {j : ℤ} {f : Cochain} (hf : graded ok j f) :
    diff ok (diff ok f) = 0 := by
  classical
  funext S
  by_cases hS : ok S
  · let t : ℕ → ℕ → ℂ := fun e a =>
      signAdd S e * signAdd (S.erase e) a *
          f ((S.erase e).erase a)
    have hexpand (e : ℕ) (he : e ∈ S) :
        signAdd S e * diff ok f (S.erase e) =
        ∑ a ∈ S.erase e, t e a := by
      by_cases hm : ok (S.erase e)
      · simp [diff,hm,t,Finset.mul_sum,mul_assoc]
      · have hzero : ∀ a ∈ S.erase e, t e a = 0 := by
          intro a ha
          have H : ¬ok ((S.erase e).erase a) := by
            intro H
            apply hm
            exact hc _ _ _ (Finset.erase_subset _ _) (Finset.erase_subset _ _) H hS
          simp [t,hf _ (fun h => H h.1)]
        simp [diff,hm,Finset.sum_eq_zero hzero]
    have expand :
        diff ok (diff ok f) S = ∑ e ∈ S, ∑ a ∈ S, if a = e then 0 else t e a := by
      simp only [diff,hS,if_true]
      apply Finset.sum_congr rfl
      intro e he
      -- unfold only the outer differential; the inner one was unfolded by simp above
      change signAdd S e * diff ok f (S.erase e) = _
      rw [hexpand e he]
      have H := Finset.sum_erase_add S (fun a => if a=e then 0 else t e a) he
      simp only [ite_true,add_zero] at H
      rw [← H]
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_neg (Finset.mem_erase.mp ha).1]
    have hanti : ∀ e ∈ S, ∀ a ∈ S,
      (if a=e then (0:ℂ) else t e a) = -(if e=a then 0 else t a e) := by
      intro e he a ha
      by_cases h : a=e
      · subst a; simp
      · simp only [h,Ne.symm h,if_false,t]
        rw [signs_anticommute he ha (Ne.symm h),Finset.erase_right_comm]
        ring
    let v : ℂ := ∑ e ∈ S, ∑ a ∈ S, if a=e then 0 else t e a
    have hv : v = -v := by
      unfold v
      calc
        (∑ e ∈ S, ∑ a ∈ S, if a=e then 0 else t e a) =
            ∑ e ∈ S, ∑ a ∈ S, -(if e=a then 0 else t a e) := by
              apply Finset.sum_congr rfl
              intro e he
              apply Finset.sum_congr rfl
              exact hanti e he
        _ = -(∑ e ∈ S, ∑ a ∈ S, if e=a then 0 else t a e) := by
              simp [Finset.sum_neg_distrib]
        _ = -(∑ e ∈ S, ∑ a ∈ S, if a=e then 0 else t e a) := by
              rw [Finset.sum_comm]
    have hv0 : v = 0 := by
      have hadd : v+v=0 := by
        calc
          v+v = -v+v := congrArg (fun x : ℂ => x+v) hv
          _ = 0 := neg_add_cancel v
      have hmul : (2:ℂ)*v=0 := by simpa [two_mul] using hadd
      rcases mul_eq_zero.mp hmul with h|h
      · norm_num at h
      · exact h
    change diff ok (diff ok f) S = 0
    rw [expand]
    exact hv0
  · change diff ok (diff ok f) S = 0
    simp [diff,hS]

end CycleGranular

