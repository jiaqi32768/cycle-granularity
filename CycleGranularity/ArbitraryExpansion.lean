module
public import CycleGranularity.CubeBasics
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def expandedAt (site : ℕ) (ok qo : Selection → Prop) (S : Selection) : Prop :=
  if site ∈ S then qo (S.erase site) else ok S ∨ qo S

noncomputable def expandHAt (site : ℕ) (qo : Selection → Prop) (f : Cochain) : Cochain :=
  fun S => by
    classical
    exact if qo S then signAdd S site * f (insert site S) else 0

noncomputable def expandPAt (site : ℕ) (ok qo : Selection → Prop) (f : Cochain) : Cochain :=
  f - diff (expandedAt site ok qo) (expandHAt site qo f) - expandHAt site qo (diff (expandedAt site ok qo) f)

private theorem site_sign_insert (site : ℕ) (S : Selection) :
    signAdd (insert site S) site = signAdd S site := by
  classical
  simp [signAdd,Finset.filter_insert]

private theorem site_sign_sq (S : Selection) (e : ℕ) :
    signAdd S e * signAdd S e = 1 := by
  unfold signAdd
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma local_filter_erase_lt (S : Selection) (e a : ℕ) :
    (S.erase e).filter (· < a) = (S.filter (· < a)).erase e := by
  ext t
  simp [and_assoc,and_comm,and_left_comm]

private lemma local_signs_anticommute {S : Selection} {e a : ℕ}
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
  rw [local_filter_erase_lt,local_filter_erase_lt,heq,← hc,pow_succ]
  ring

private theorem site_sign_swap (site : ℕ) (S : Selection) (hz : site ∉ S)
    (e : ℕ) (he : e ∈ S) :
    signAdd S site * signAdd (insert site S) e =
      -(signAdd S e * signAdd (S.erase e) site) := by
  classical
  have hn : site ≠ e := by intro h; subst e; exact hz he
  have hanti := local_signs_anticommute
    (S := insert site S) (e := site) (a := e)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he) hn
  rw [Finset.erase_insert hz, Finset.erase_insert_of_ne hn,
    site_sign_insert, site_sign_insert] at hanti
  have h1 := site_sign_sq S e
  have h2 := site_sign_sq (insert site S) e
  linear_combination (signAdd S e * signAdd (insert site S) e) * hanti -
    (signAdd S site * signAdd (insert site S) e) * h1 -
    (signAdd S e * signAdd (S.erase e) site) * h2

variable {site : ℕ} {ok qo : Selection → Prop}

theorem expandH_gradedAt (q0 : ∀ S, qo S → site ∉ S) {j : ℤ} {f : Cochain}
    (hf : graded (expandedAt site ok qo) j f) :
    graded (expandedAt site ok qo) (j-1) (expandHAt site qo f) := by
  classical
  intro S hs
  by_cases hq : qo S
  · have hz := q0 S hq
    have hj : (S.card : ℤ) ≠ j-1 := by
      intro h
      apply hs
      exact ⟨by simp [expandedAt,hz,hq], h⟩
    have hc := Finset.card_insert_of_notMem hz
    have hf' : ¬(expandedAt site ok qo (insert site S) ∧ ((insert site S).card : ℤ) = j) := by
      rintro ⟨_,h⟩
      apply hj
      omega
    simp [expandHAt,hq,hf _ hf']
  · simp [expandHAt,hq]

private theorem expandP_insert_zeroAt
    (q0 : ∀ S, qo S → site ∉ S) (f : Cochain) (S : Selection)
    (hq : qo S) :
    expandPAt site ok qo f (insert site S) = 0 := by
  classical
  have h0 := q0 S hq
  have hnot : ¬qo (insert site S) := fun h => (q0 _ h) (Finset.mem_insert_self _ _)
  have hd : diff (expandedAt site ok qo) (expandHAt site qo f) (insert site S) = f (insert site S) := by
    simp only [diff, expandedAt, Finset.mem_insert_self, if_true, Finset.erase_insert h0, hq]
    rw [Finset.sum_insert h0]
    simp only [expandHAt,Finset.erase_insert h0,hq,if_true]
    rw [site_sign_insert, ← mul_assoc, site_sign_sq, one_mul]
    have hz : (∑ e ∈ S, signAdd (insert site S) e *
        (if qo ((insert site S).erase e) then
          signAdd ((insert site S).erase e) site * f (insert site ((insert site S).erase e)) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hn : site ≠ e := by intro h; subst e; exact h0 he
      have hm : site ∈ (insert site S).erase e := Finset.mem_erase.mpr ⟨hn, Finset.mem_insert_self _ _⟩
      have hq' : ¬qo ((insert site S).erase e) := fun h => q0 _ h hm
      simp [hq']
    rw [hz,add_zero]
  simp [expandPAt,hd,expandHAt,hnot]

private theorem expandP_quotientAt
    (q0 : ∀ S, qo S → site ∉ S) {j : ℤ} {f : Cochain}
    (hf : graded (expandedAt site ok qo) j f) (S : Selection) (hq : qo S) :
    expandPAt site ok qo f S = 0 := by
  classical
  have h0 := q0 S hq
  have heS : expandedAt site ok qo S := by simp [expandedAt,h0,hq]
  have heI : expandedAt site ok qo (insert site S) := by simp [expandedAt,Finset.erase_insert h0,hq]
  have hrel : signAdd S site * diff (expandedAt site ok qo) f (insert site S) =
      f S - diff (expandedAt site ok qo) (expandHAt site qo f) S := by
    simp only [diff,heS,heI,if_true]
    rw [Finset.sum_insert h0]
    simp only [Finset.erase_insert h0,site_sign_insert]
    rw [mul_add, ← mul_assoc, site_sign_sq, one_mul,Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (f S + ·)
    apply Finset.sum_congr rfl
    intro e he
    have hn : site ≠ e := by intro h; subst e; exact h0 he
    rw [← mul_assoc, site_sign_swap site S h0 e he, Finset.erase_insert_of_ne hn]
    by_cases hqe : qo (S.erase e)
    · simp [expandHAt,hqe]
      ring
    · have hni : ¬expandedAt site ok qo (insert site (S.erase e)) := by
        have hh : site ∉ S.erase e := fun hh => h0 (Finset.mem_of_mem_erase hh)
        simp [expandedAt, Finset.erase_insert hh,hqe]
      have hz := hf (insert site (S.erase e)) (fun h => hni h.1)
      simp [expandHAt,hqe,hz]
  simp [expandPAt, expandHAt,hq,hrel]

theorem expandP_gradedAt (o0 : ∀ S, ok S → site ∉ S) (q0 : ∀ S, qo S → site ∉ S)
    {j : ℤ} {f : Cochain} (hf : graded (expandedAt site ok qo) j f) :
    graded ok j (expandPAt site ok qo f) := by
  classical
  have hh := expandH_gradedAt (ok := ok) q0 hf
  have hh' : graded (expandedAt site ok qo) j (diff (expandedAt site ok qo) (expandHAt site qo f)) := by
    simpa only [sub_add_cancel] using diff_graded hh
  have hh'' : graded (expandedAt site ok qo) j (expandHAt site qo (diff (expandedAt site ok qo) f)) := by
    simpa only [add_sub_cancel_right] using expandH_gradedAt (ok := ok) q0 (diff_graded hf)
  have hp : graded (expandedAt site ok qo) j (expandPAt site ok qo f) :=
    graded_sub (graded_sub hf hh') hh''
  intro S hs
  by_cases H : expandedAt site ok qo S ∧ (S.card : ℤ) = j
  · by_cases h0 : site ∈ S
    · have hq : qo (S.erase site) := by simpa [expandedAt,h0] using H.1
      rw [← Finset.insert_erase h0]
      exact expandP_insert_zeroAt q0 f _ hq
    · have hq : qo S := by
        have hor : ok S ∨ qo S := by simpa [expandedAt,h0] using H.1
        exact hor.resolve_left (fun h => hs ⟨h,H.2⟩)
      exact expandP_quotientAt q0 hf _ hq
  · exact hp S H

theorem expand_old_gradedAt (o0 : ∀ S, ok S → site ∉ S) {j : ℤ} {f : Cochain}
    (hf : graded ok j f) : graded (expandedAt site ok qo) j f := by
  intro S hs
  apply hf S
  rintro ⟨ho,hc⟩
  exact hs ⟨by simp [expandedAt,o0 S ho,ho],hc⟩

theorem expand_old_diffAt
    (o0 : ∀ S, ok S → site ∉ S) (q0 : ∀ S, qo S → site ∉ S)
    (disj : ∀ S, qo S → ¬ ok S)
    (noUp : ∀ S e, qo S → e ∈ S → ¬ ok (S.erase e))
    {j : ℤ} {f : Cochain} (hf : graded ok j f) :
    diff (expandedAt site ok qo) f = diff ok f := by
  classical
  funext S
  by_cases ho : ok S
  · simp [diff,expandedAt,o0 S ho,ho]
  · by_cases hn : expandedAt site ok qo S
    · simp only [diff,hn,ho,if_true,if_false]
      apply Finset.sum_eq_zero
      intro e he
      have hno : ¬ok (S.erase e) := by
        by_cases h0 : site ∈ S
        · have hq : qo (S.erase site) := by simpa [expandedAt,h0] using hn
          by_cases he0 : e = site
          · simpa [he0] using disj _ hq
          · exact fun hh => o0 _ hh (Finset.mem_erase.mpr ⟨Ne.symm he0,h0⟩)
        · have hq : qo S := by simpa [expandedAt,h0,ho] using hn
          exact noUp S e hq he
      rw [hf _ (fun h => hno h.1), mul_zero]
    · simp [diff,hn,ho]

private theorem expandH_oldAt (o0 : ∀ S, ok S → site ∉ S) {j : ℤ} {f : Cochain}
    (hf : graded ok j f) : expandHAt site qo f = 0 := by
  classical
  funext S
  have h := hf (insert site S) (fun h => o0 _ h.1 (Finset.mem_insert_self _ _))
  simp [expandHAt,h]

theorem expandP_oldAt
    (o0 : ∀ S, ok S → site ∉ S) (q0 : ∀ S, qo S → site ∉ S)
    (disj : ∀ S, qo S → ¬ ok S)
    (noUp : ∀ S e, qo S → e ∈ S → ¬ ok (S.erase e))
    {j : ℤ} {f : Cochain} (hf : graded ok j f) :
    expandPAt site ok qo f = f := by
  rw [expandPAt, expandH_oldAt (qo := qo) o0 hf, diff_zero, sub_zero,
    expand_old_diffAt o0 q0 disj noUp hf, expandH_oldAt (qo := qo) o0 (diff_graded hf), sub_zero]

private theorem expandH_zeroAt : expandHAt site qo 0 = 0 := by
  classical
  funext S
  simp [expandHAt]

theorem expand_exact_iffAt
    (o0 : ∀ S, ok S → site ∉ S) (q0 : ∀ S, qo S → site ∉ S)
    (disj : ∀ S, qo S → ¬ ok S)
    (noUp : ∀ S e, qo S → e ∈ S → ¬ ok (S.erase e))
    (sq : ∀ j f, graded (expandedAt site ok qo) j f →
      diff (expandedAt site ok qo) (diff (expandedAt site ok qo) f) = 0)
    (j : ℤ) : exactAt ok j ↔ exactAt (expandedAt site ok qo) j := by
  constructor
  · intro he f hf hdf
    have hp := expandP_gradedAt o0 q0 hf
    have hdP : diff ok (expandPAt site ok qo f) = 0 := by
      rw [← expand_old_diffAt o0 q0 disj noUp hp, expandPAt, diff_sub, diff_sub,
        hdf, sq _ _ (expandH_gradedAt q0 hf), expandH_zeroAt, diff_zero]
      simp
    obtain ⟨g,hg,hdg⟩ := he _ hp hdP
    refine ⟨g + expandHAt site qo f, graded_add (expand_old_gradedAt o0 hg) (expandH_gradedAt q0 hf), ?_⟩
    rw [diff_add, expand_old_diffAt o0 q0 disj noUp hg, hdg, expandPAt, hdf, expandH_zeroAt, sub_zero]
    abel
  · intro he f hf hdf
    have hfn := expand_old_gradedAt (qo := qo) o0 hf
    have hdfn : diff (expandedAt site ok qo) f = 0 := by
      rw [expand_old_diffAt o0 q0 disj noUp hf,hdf]
    obtain ⟨g,hg,hdg⟩ := he f hfn hdfn
    have hp := expandP_gradedAt o0 q0 hg
    refine ⟨expandPAt site ok qo g,hp,?_⟩
    rw [← expand_old_diffAt o0 q0 disj noUp hp, expandPAt, diff_sub, diff_sub,
      hdg, sq _ _ (expandH_gradedAt q0 hg), expandH_oldAt (qo := qo) o0 hf, diff_zero]
    simp

theorem expand_granular_iffAt
    (o0 : ∀ S, ok S → site ∉ S) (q0 : ∀ S, qo S → site ∉ S)
    (disj : ∀ S, qo S → ¬ ok S)
    (noUp : ∀ S e, qo S → e ∈ S → ¬ ok (S.erase e))
    (sq : ∀ j f, graded (expandedAt site ok qo) j f →
      diff (expandedAt site ok qo) (diff (expandedAt site ok qo) f) = 0) :
    granular ok ↔ granular (expandedAt site ok qo) := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j, fun i hi => (expand_exact_iffAt o0 q0 disj noUp sq i).mp (hj i hi)⟩
  · rintro ⟨j,hj⟩
    refine ⟨j, fun i hi => (expand_exact_iffAt o0 q0 disj noUp sq i).mpr (hj i hi)⟩

end CycleGranular
