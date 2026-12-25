module
public import CycleGranularity.Core

@[expose] public section
open scoped BigOperators
namespace CycleGranular

theorem diff_zero (ok : Selection → Prop) : diff ok 0 = 0 := by
  classical
  funext S
  simp [diff]

theorem diff_add (ok : Selection → Prop) (f g : Cochain) :
    diff ok (f+g) = diff ok f + diff ok g := by
  classical
  funext S
  by_cases h : ok S <;>
    simp [diff, h, mul_add, Finset.sum_add_distrib]

theorem diff_sub (ok : Selection → Prop) (f g : Cochain) :
    diff ok (f-g) = diff ok f - diff ok g := by
  classical
  funext S
  by_cases h : ok S <;>
    simp [diff, h, mul_sub, Finset.sum_sub_distrib]

theorem graded_zero (ok : Selection → Prop) (j : ℤ) : graded ok j 0 :=
  fun _ _ => rfl

theorem graded_add {ok : Selection → Prop} {j : ℤ} {f g : Cochain}
    (hf : graded ok j f) (hg : graded ok j g) :
    graded ok j (f+g) := by
  intro S hS
  simp [hf S hS, hg S hS]

theorem graded_sub {ok : Selection → Prop} {j : ℤ} {f g : Cochain}
    (hf : graded ok j f) (hg : graded ok j g) :
    graded ok j (f-g) := by
  intro S hS
  simp [hf S hS, hg S hS]

theorem diff_graded {ok : Selection → Prop} {j : ℤ} {f : Cochain}
    (hf : graded ok j f) : graded ok (j+1) (diff ok f) := by
  classical
  intro S hS
  by_cases h : ok S
  · have hj : (S.card : ℤ) ≠ j+1 := fun e => hS ⟨h,e⟩
    simp only [diff,h,if_true]
    apply Finset.sum_eq_zero
    intro e he
    have hc : (S.erase e).card + 1 = S.card := Finset.card_erase_add_one he
    have hcard : ¬(ok (S.erase e) ∧ ((S.erase e).card : ℤ)=j) := by
      rintro ⟨_, H⟩
      apply hj
      omega
    rw [hf _ hcard,mul_zero]
  · simp [diff,h]

theorem granular_impossible {ok : Selection → Prop}
    (h : ∀ S, ¬ok S) : granular ok := by
  refine ⟨0, ?_⟩
  intro j hj f hf hd
  have z : f = 0 := by
    funext S
    apply hf
    exact fun hp => h S hp.1
  subst f
  exact ⟨0,graded_zero _ _,diff_zero _⟩

/-- If two admissibility predicates agree on every selection, their
    exactness statements agree. -/
theorem exactAt_congr {ok ok' : Selection → Prop} (h : ∀ S, ok S ↔ ok' S)
    (j : ℤ) : exactAt ok j ↔ exactAt ok' j := by
  have eq : ok = ok' := funext (fun S => propext (h S))
  rw [eq]

theorem granular_congr {ok ok' : Selection → Prop} (h : ∀ S, ok S ↔ ok' S) :
    granular ok ↔ granular ok' := by
  have eq : ok = ok' := funext (fun S => propext (h S))
  rw [eq]

/-- The graded exactness problem is unchanged by a degree-preserving,
    invertible chain coordinate transformation on supported functions. -/
theorem exactAt_transport {ok ok' : Selection → Prop}
    (F G : Cochain → Cochain)
    (hF : ∀ j f, graded ok j f → graded ok' j (F f))
    (hG : ∀ j f, graded ok' j f → graded ok j (G f))
    (inv1 : ∀ j f, graded ok j f → G (F f) = f)
    (inv2 : ∀ j f, graded ok' j f → F (G f) = f)
    (chainF : ∀ j f, graded ok j f → diff ok' (F f) = F (diff ok f))
    (chainG : ∀ j f, graded ok' j f → diff ok (G f) = G (diff ok' f))
    (F0 : F 0 = 0) (G0 : G 0 = 0) (j : ℤ) :
    exactAt ok j ↔ exactAt ok' j := by
  constructor
  · intro h f hf hd
    have z : diff ok (G f) = 0 := by rw [chainG j f hf, hd, G0]
    obtain ⟨g,hg,hg'⟩ := h (G f) (hG j f hf) z
    refine ⟨F g,hF (j-1) g hg,?_⟩
    rw [chainF (j-1) g hg,hg',inv2 j f hf]
  · intro h f hf hd
    have z : diff ok' (F f) = 0 := by rw [chainF j f hf, hd, F0]
    obtain ⟨g,hg,hg'⟩ := h (F f) (hF j f hf) z
    refine ⟨G g,hG (j-1) g hg,?_⟩
    rw [chainG (j-1) g hg,hg',inv1 j f hf]
end CycleGranular

