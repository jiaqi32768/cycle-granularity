module
public import CycleGranularity.CubeBasics

@[expose] public section
open scoped BigOperators
namespace CycleGranular

lemma succmod_ne {n e : ℕ} (hn : 3 ≤ n) (he : e < n) :
    (e+1)%n ≠ e := by
  by_cases h : e+1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have : e+1 = n := by omega
    rw [this,Nat.mod_self]
    omega

lemma degree_sum {n : ℕ} (hn : 3 ≤ n) {S : Selection}
    (hs : S ⊆ Finset.range n) :
    (∑ i : Fin n, degreeIn n S i.val) = 2 * S.card := by
  classical
  have localCount : ∀ i : Fin n, degreeIn n S i.val =
      ∑ e ∈ S, (if cyclicIncidence n i.val e then 1 else 0) := by
    intro i
    simp [degreeIn,Finset.sum_boole]
  simp_rw [localCount]
  rw [Finset.sum_comm]
  have two : ∀ e ∈ S, (∑ i : Fin n, (if cyclicIncidence n i.val e then 1 else 0)) = 2 := by
    intro e he
    have hlt : e < n := Finset.mem_range.mp (hs he)
    let i : Fin n := ⟨e,hlt⟩
    let k : Fin n := ⟨(e+1)%n,Nat.mod_lt _ (by omega)⟩
    have hik : i ≠ k := by
      intro E
      have H := congrArg Fin.val E
      exact succmod_ne hn hlt H.symm
    have hf : Finset.univ.filter (fun q : Fin n => cyclicIncidence n q.val e) = {i,k} := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      unfold cyclicIncidence
      constructor
      · rintro (h|h)
        · exact Or.inl (Fin.ext h.symm)
        · exact Or.inr (Fin.ext h.symm)
      · rintro (rfl|rfl) <;> simp [i,k]
    rw [Finset.sum_boole]
    rw [hf]
    simp [hik]
  rw [Finset.sum_congr rfl two]
  simp
  omega

lemma weight_card {n : ℕ} (hn : 3 ≤ n) (μ : Fin n → ℕ) {S : Selection}
    (hs : cycleAllowed n μ S) :
    weightSum n μ = (vertexSet n μ S).card + 2 * (S.card : ℤ) := by
  classical
  have hlocal : ∀ i : Fin n, μ i =
      degreeIn n S i.val + (if μ i = degreeIn n S i.val + 1 then 1 else 0) := by
    intro i
    obtain ⟨lo,hi⟩ := hs.2 i
    split <;> omega
  have hnat : (∑ i, μ i) = (vertexSet n μ S).card + 2 * S.card := by
    rw [Finset.sum_congr rfl (fun i _ => hlocal i)]
    rw [Finset.sum_add_distrib, degree_sum hn hs.1]
    rw [Nat.add_comm]
    congr 1
    simp [vertexSet,Finset.sum_boole]
  unfold weightSum
  exact_mod_cast hnat


lemma degree_erase_add {n : ℕ} {S : Selection} {e i : ℕ}
    (he : e ∈ S) (hi : cyclicIncidence n i e) :
    degreeIn n (S.erase e) i + 1 = degreeIn n S i := by
  classical
  unfold degreeIn
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (by simp [he,hi])

lemma vertex_present_of_edge {n : ℕ} {μ : Fin n → ℕ}
    {S : Selection} {e : ℕ} {i : Fin n}
    (he : e ∈ S) (hi : cyclicIncidence n i.val e)
    (hs : cycleAllowed n μ S) (ht : cycleAllowed n μ (S.erase e)) :
    i ∈ vertexSet n μ (S.erase e) := by
  have h := degree_erase_add he hi
  obtain ⟨a,b⟩ := hs.2 i
  obtain ⟨c,d⟩ := ht.2 i
  simp [vertexSet]
  omega

lemma ceSign_nonseam {n : ℕ} {μ : Fin n → ℕ}
    {S : Selection} {e : ℕ} (h : e+1<n) :
    ceSign n μ S e = signAdd S e := by
  classical
  have empty : (vertexSet n μ (S.erase e)).filter
      (fun i : Fin n => e < i.val ∧ i.val < e+1) = ∅ := by
    ext i
    simp
    omega
  unfold ceSign
  simp [Nat.mod_eq_of_lt h,min_eq_left (Nat.le_succ e),max_eq_right (Nat.le_succ e),empty]

lemma ceSign_seam {n : ℕ} (hn : 3 ≤ n) {μ : Fin n → ℕ}
    {S : Selection} (he : n-1 ∈ S)
    (hs : cycleAllowed n μ S) (ht : cycleAllowed n μ (S.erase (n-1))) :
    ceSign n μ S (n-1) =
      (-1 : ℂ) ^ (weightSum n μ).toNat * signAdd S (n-1) := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨n-1,by omega⟩
  have htop : n-1+1=n := by omega
  have hi : cyclicIncidence n i.val (n-1) := by
    simp [cyclicIncidence,i,htop]
  have hk : cyclicIncidence n k.val (n-1) := by
    simp [cyclicIncidence,k]
  have vi := vertex_present_of_edge he hi hs ht
  have vk := vertex_present_of_edge he hk hs ht
  let T := vertexSet n μ (S.erase (n-1))
  have ik : i ≠ k := by
    intro h
    have H := congrArg Fin.val h
    simp [i,k] at H
    omega
  have qeq : T.filter (fun a : Fin n => 0<a.val ∧ a.val<n-1) =
      (T.erase i).erase k := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_erase]
    have a_lt := a.isLt
    have i_eq : a = i ↔ a.val=0 := by simp [Fin.ext_iff,i]
    have k_eq : a = k ↔ a.val=n-1 := by simp [Fin.ext_iff,k]
    rw [show (a ≠ k) ↔ a.val ≠ n-1 from not_congr k_eq,
        show (a ≠ i) ↔ a.val ≠ 0 from not_congr i_eq]
    have lin : (0 < a.val ∧ a.val < n-1) ↔ (a.val ≠ n-1 ∧ a.val ≠ 0) := by omega
    rw [lin]
    tauto
  have cv1 : (T.erase i).card+1=T.card := Finset.card_erase_add_one vi
  have cv2 : ((T.erase i).erase k).card+1=(T.erase i).card :=
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ik.symm,show k∈T from vk⟩)
  have hc := weight_card hn μ ht
  have hW : 0 ≤ weightSum n μ := by
    unfold weightSum
    positivity
  have modEq : (((T.erase i).erase k).card % 2) = (weightSum n μ).toNat % 2 := by
    change weightSum n μ = (T.card : ℤ) + 2 * ((S.erase (n-1)).card : ℤ) at hc
    omega
  unfold ceSign
  simp only [htop,Nat.mod_self,min_eq_right (Nat.zero_le _),max_eq_left (Nat.zero_le _)]
  change (-1:ℂ) ^ (T.filter (fun a : Fin n => 0<a.val ∧ a.val<n-1)).card * _ = _
  rw [qeq,neg_one_pow_eq_pow_mod_two ((T.erase i).erase k).card,
    neg_one_pow_eq_pow_mod_two (weightSum n μ).toNat,modEq]

noncomputable def seamGauge (n : ℕ) (μ : Fin n → ℕ) (S : Selection) : ℂ :=
  if n-1 ∈ S then (-1 : ℂ) ^ (weightSum n μ).toNat else 1

noncomputable def gaugeC (n : ℕ) (μ : Fin n → ℕ) (f : Cochain) : Cochain :=
  fun S => seamGauge n μ S * f S

lemma gauge_sq (n : ℕ) (μ : Fin n → ℕ) (S : Selection) :
    seamGauge n μ S * seamGauge n μ S = 1 := by
  unfold seamGauge
  split
  · rw [← mul_pow]
    norm_num
  · norm_num

lemma gauge_invol (n : ℕ) (μ : Fin n → ℕ) (f : Cochain) :
    gaugeC n μ (gaugeC n μ f) = f := by
  funext S
  simp [gaugeC,← mul_assoc,gauge_sq]

lemma gauge_zero (n : ℕ) (μ : Fin n → ℕ) :
    gaugeC n μ 0 = 0 := by
  funext S
  simp [gaugeC]

lemma gauge_graded {n : ℕ} {μ : Fin n → ℕ} {j : ℤ} {f : Cochain}
    (hf : graded (cycleAllowed n μ) j f) :
    graded (cycleAllowed n μ) j (gaugeC n μ f) := by
  intro S hS
  simp [gaugeC,hf S hS]

lemma ce_gauge_chain {n : ℕ} (hn : 3≤n) (μ : Fin n → ℕ)
    {j : ℤ} {f : Cochain} (hf : graded (cycleAllowed n μ) j f) :
    ceDiff n μ (gaugeC n μ f) = gaugeC n μ (diff (cycleAllowed n μ) f) := by
  classical
  funext S
  by_cases hs : cycleAllowed n μ S
  · simp only [ceDiff,diff,gaugeC,hs,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ht : cycleAllowed n μ (S.erase e)
    · rw [if_pos ht]
      have hlt := Finset.mem_range.mp (hs.1 he)
      by_cases H : e+1<n
      · have hneq : e ≠ n-1 := by omega
        rw [ceSign_nonseam H]
        simp [seamGauge,Finset.mem_erase,hneq,Ne.symm hneq]
        ring
      · have eq : e=n-1 := by omega
        subst e
        rw [ceSign_seam hn he hs ht]
        simp [seamGauge,he]
        ring
    · simp [ht,hf _ (fun h => ht h.1)]
  · simp [ceDiff,diff,gaugeC,hs]

theorem ceExactAt_iff (n : ℕ) (hn : 3≤n) (μ : Fin n → ℕ) (p : ℤ) :
    ceExactAt n μ p ↔ exactAt (cycleAllowed n μ) (weightSum n μ - p) := by
  unfold ceExactAt ceGraded exactAt
  have hdeg : weightSum n μ - (p+1) = weightSum n μ - p - 1 := by omega
  rw [hdeg]
  constructor
  · intro h f hf hd
    have z : ceDiff n μ (gaugeC n μ f) = 0 := by
      rw [ce_gauge_chain hn μ hf, hd, gauge_zero]
    obtain ⟨g,hg,hg'⟩ := h (gaugeC n μ f) (gauge_graded hf) z
    refine ⟨gaugeC n μ g,gauge_graded hg,?_⟩
    have hgauge := ce_gauge_chain hn μ (gauge_graded hg)
    rw [gauge_invol,hg'] at hgauge
    have H := congrArg (gaugeC n μ) hgauge
    simpa [gauge_invol] using H.symm
  · intro h f hf hd
    have hgauge := ce_gauge_chain hn μ (gauge_graded hf)
    rw [gauge_invol,hd] at hgauge
    have H := congrArg (gaugeC n μ) hgauge
    have z : diff (cycleAllowed n μ) (gaugeC n μ f) = 0 := by
      simpa [gauge_invol,gauge_zero] using H.symm
    obtain ⟨g,hg,hg'⟩ := h (gaugeC n μ f) (gauge_graded hf) z
    refine ⟨gaugeC n μ g,gauge_graded hg,?_⟩
    rw [ce_gauge_chain hn μ hg,hg',gauge_invol]

theorem ce_concentration_of_edge_concentration
    (h : ∀ (n : ℕ) (_ : 3 ≤ n) (μ : Fin n → ℕ), granular (cycleAllowed n μ)) :
    cycleGranularStatement := by
  intro n hn μ
  obtain ⟨j,hj⟩ := h n hn μ
  refine ⟨weightSum n μ - j,?_⟩
  intro q hq
  apply (ceExactAt_iff n hn μ q).2
  apply hj
  omega


/-- Insertion of an unused edge creates a legal CE basis monomial
    exactly when its two endpoint vertex generators are selected. -/
theorem cycle_allowed_insert_iff {n : ℕ} {μ : Fin n → ℕ} {S : Selection}
    (hs : cycleAllowed n μ S) {e : ℕ} (he : e<n) (hne : e∉S) :
    cycleAllowed n μ (insert e S) ↔
      ∀ i : Fin n, cyclicIncidence n i.val e → i∈vertexSet n μ S := by
  classical
  have count (i : Fin n) : degreeIn n (insert e S) i.val =
      degreeIn n S i.val + if cyclicIncidence n i.val e then 1 else 0 := by
    unfold degreeIn
    rw [Finset.filter_insert]
    by_cases H : cyclicIncidence n i.val e
    · have hm : e ∉ S.filter (cyclicIncidence n i.val) := by simp [hne]
      simp [H,Finset.card_insert_of_notMem hm]
    · simp [H]
  constructor
  · intro H i hi
    obtain ⟨a,b⟩ := hs.2 i
    obtain ⟨c,d⟩ := H.2 i
    rw [count,if_pos hi] at c d
    simp [vertexSet]
    omega
  · intro H
    refine ⟨?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact Finset.mem_range.mpr he
      · exact hs.1 ha
    intro i
    obtain ⟨a,b⟩ := hs.2 i
    rw [count]
    by_cases hi : cyclicIncidence n i.val e
    · have h := H i hi
      simp only [vertexSet,Finset.mem_filter,Finset.mem_univ,true_and] at h
      simp [hi,h]
    · simp [hi,a,b]

/-- Homological degree of the actual wedge monomial. -/
theorem wedge_degree {n : ℕ} (hn : 3≤n) (μ : Fin n → ℕ) {S : Selection}
    (hs : cycleAllowed n μ S) :
    (vertexSet n μ S).card + (S.card : ℤ) = weightSum n μ - (S.card : ℤ) := by
  have H := weight_card hn μ hs
  omega

end CycleGranular

