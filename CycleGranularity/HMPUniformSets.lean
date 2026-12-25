module
public import CycleGranularity.HMPUniform
public import CycleGranularity.Core
public import Mathlib.Tactic.Abel

@[expose] public section
namespace HMPUniform
open CycleGranular

instance {K : Type*} [AddCommGroup K] : SignedCoeff K where
  sub_zero := sub_zero
  zero_sub := zero_sub
  sub_self := sub_self
  neg_zero := neg_zero
  of_sub_zero := sub_eq_zero.mp
  interchange := by intros; abel
  recover := by intros; abel

/-- Increasing labels of the occupied vertices; arbitrary initial offset
makes prefix stripping order preserving, including at the left boundary. -/
def encodeP (lo : ℕ) : (n : ℕ) → P n → Selection
  | 0, _ => ∅
  | 1, false => ∅
  | 1, true => {lo}
  | n+2, .inl t => encodeP (lo+1) (n+1) t
  | n+2, .inr t => insert lo (encodeP (lo+2) n t)

theorem encode_bounds :
    ∀ (n lo : ℕ) (x : P n) (e : ℕ), e ∈ encodeP lo n x → lo ≤ e ∧ e < lo+n
  | 0, _, _, _, he => by simp [encodeP] at he
  | 1, lo, false, _, he => by simp [encodeP] at he
  | 1, lo, true, e, he => by simp [encodeP] at he; omega
  | n+2, lo, .inl t, e, he => by
    have h := encode_bounds (n+1) (lo+1) t e he
    omega
  | n+2, lo, .inr t, e, he => by
    rw [encodeP, Finset.mem_insert] at he
    rcases he with rfl | he
    · omega
    · have h := encode_bounds n (lo+2) t e he; omega

theorem below_notMem (lo k n : ℕ) (t : P n) (h : k < lo) : k ∉ encodeP lo n t := by
  intro hk
  have h' := (encode_bounds n lo t k hk).1
  omega

@[simp] theorem encode_prepend0 (n lo : ℕ) (t : P n) :
    encodeP lo (n+1) (prepend0 n t) = encodeP (lo+1) n t := by
  cases n <;> rfl

@[simp] theorem encode_snoc0 : ∀ (n lo : ℕ) (t : P n),
    encodeP lo (n+1) (snoc0 n t) = encodeP lo n t
  | 0, _, _ => rfl
  | 1, _, false => rfl
  | 1, _, true => rfl
  | n+2, lo, .inl t => encode_snoc0 (n+1) (lo+1) t
  | n+2, lo, .inr t => by simp only [snoc0, encodeP, encode_snoc0]

@[simp] theorem encode_pad (n lo : ℕ) (t : P n) :
    encodeP lo (n+2) (pad n t) = encodeP (lo+1) n t := by
  simp [pad]

@[simp] theorem encode_card : ∀ (n lo : ℕ) (t : P n), ((encodeP lo n t).card : ℤ) = wt n t
  | 0, _, _ => by simp [encodeP, wt]
  | 1, _, false => by simp [encodeP, wt]
  | 1, _, true => by simp [encodeP, wt]
  | n+2, lo, .inl t => encode_card (n+1) (lo+1) t
  | n+2, lo, .inr t => by
    have h : lo ∉ encodeP (lo+2) n t := below_notMem _ _ _ _ (by omega)
    simp [encodeP, wt, Finset.card_insert_of_notMem h, encode_card, add_comm]

theorem encode_injective : ∀ (n lo : ℕ), Function.Injective (encodeP lo n)
  | 0, _ => by intro x y _; cases x; cases y; rfl
  | 1, lo => by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (Finset.singleton_ne_empty lo h.symm).elim
    · exact (Finset.singleton_ne_empty lo h).elim
    · rfl
  | n+2, lo => by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (encode_injective (n+1) (lo+1) h)
      | inr y =>
        change encodeP (lo+1) (n+1) x = insert lo (encodeP (lo+2) n y) at h
        have h' : lo ∈ encodeP (lo+1) (n+1) x := by rw [h]; exact Finset.mem_insert_self _ _
        exact (below_notMem _ _ _ _ (by omega) h').elim
    | inr x =>
      cases y with
      | inl y =>
        change insert lo (encodeP (lo+2) n x) = encodeP (lo+1) (n+1) y at h
        have h' : lo ∈ encodeP (lo+1) (n+1) y := by rw [← h]; exact Finset.mem_insert_self _ _
        exact (below_notMem _ _ _ _ (by omega) h').elim
      | inr y =>
        change insert lo (encodeP (lo+2) n x) = insert lo (encodeP (lo+2) n y) at h
        have h' := congrArg (fun A : Finset ℕ => A.erase lo) h
        simp only [Finset.erase_insert (below_notMem (lo+2) lo n x (by omega)), Finset.erase_insert (below_notMem (lo+2) lo n y (by omega))] at h'
        exact congrArg Sum.inr (encode_injective n (lo+2) h')

noncomputable def raw (f : Cochain) (s : Selection) : ℂ :=
  ∑ e ∈ s, signAdd s e * f (s.erase e)

theorem raw_insertMin (f : Cochain) (s : Selection) (lo : ℕ)
    (hm : ∀ e ∈ s, lo < e) :
    raw f (insert lo s) = f s - raw (fun t => f (insert lo t)) s := by
  classical
  have hn : lo ∉ s := by intro h; exact (Nat.lt_irrefl _ (hm _ h))
  have hfilter : (s.filter (· < lo)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ha
    exact Nat.lt_asymm hh (hm _ ha)
  have hsign0 : signAdd (insert lo s) lo = 1 := by
    simp [signAdd, Finset.filter_insert, hfilter]
  have hsign (e : ℕ) (he : e ∈ s) : signAdd (insert lo s) e = -signAdd s e := by
    have hnot : lo ∉ s.filter (· < e) := by simp [hn]
    simp [signAdd, Finset.filter_insert, hm e he, Finset.card_insert_of_notMem hnot, pow_succ]
  simp only [raw, Finset.sum_insert hn, hsign0, Finset.erase_insert hn, one_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (f s + ·)
  apply Finset.sum_congr rfl
  intro e he
  rw [hsign e he, Finset.erase_insert_of_ne (Nat.ne_of_lt (hm e he)), neg_mul]

theorem d_encodeP : ∀ (n lo : ℕ) (f : Cochain) (t : P n),
    d n (fun x => f (encodeP lo n x)) t = raw f (encodeP lo n t)
  | 0, _, _, _ => by simp [d, raw, encodeP]
  | 1, _, _, false => by simp [d, raw, encodeP]
  | 1, lo, f, true => by simp [d, raw, encodeP, signAdd, Finset.filter_singleton]
  | n+2, lo, f, .inl t => d_encodeP (n+1) (lo+1) f t
  | n+2, lo, f, .inr t => by
    have hm (e : ℕ) (he : e ∈ encodeP (lo+2) n t) : lo < e := by
      have h := (encode_bounds n (lo+2) t e he).1; omega
    change f (encodeP (lo+1) (n+1) (prepend0 n t)) -
      d n (fun x => f (insert lo (encodeP (lo+2) n x))) t = raw f (insert lo (encodeP (lo+2) n t))
    rw [raw_insertMin _ _ _ hm, encode_prepend0, d_encodeP n (lo+2) (fun A => f (insert lo A))]

def encodeC (n lo : ℕ) : C n → Selection
  | .inl t => encodeP (lo+1) (n+2) t
  | .inr t => insert lo (encodeP (lo+2) n t)

@[simp] theorem encodeC_card (n lo : ℕ) (t : C n) : ((encodeC n lo t).card : ℤ) = cwt n t := by
  cases t with
  | inl t => exact encode_card (n+2) (lo+1) t
  | inr t =>
    have h : lo ∉ encodeP (lo+2) n t := below_notMem _ _ _ _ (by omega)
    simp [encodeC, cwt, Finset.card_insert_of_notMem h, encode_card, add_comm]

theorem d_encodeC (n lo : ℕ) (f : Cochain) (t : C n) :
    dc n (fun x => f (encodeC n lo x)) t = raw f (encodeC n lo t) := by
  cases t with
  | inl t => exact d_encodeP (n+2) (lo+1) f t
  | inr t =>
    have hm (e : ℕ) (he : e ∈ encodeP (lo+2) n t) : lo < e := by
      have h := (encode_bounds n (lo+2) t e he).1; omega
    change f (encodeP (lo+1) (n+2) (pad n t)) -
      d n (fun x => f (insert lo (encodeP (lo+2) n x))) t = raw f (insert lo (encodeP (lo+2) n t))
    rw [raw_insertMin _ _ _ hm, encode_pad, d_encodeP n (lo+2) (fun A => f (insert lo A))]

theorem encodeC_injective (n lo : ℕ) : Function.Injective (encodeC n lo) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (encode_injective (n+2) (lo+1) h)
    | inr y =>
      change encodeP (lo+1) (n+2) x = insert lo (encodeP (lo+2) n y) at h
      have h' : lo ∈ encodeP (lo+1) (n+2) x := by rw [h]; exact Finset.mem_insert_self _ _
      exact (below_notMem _ _ _ _ (by omega) h').elim
  | inr x =>
    cases y with
    | inl y =>
      change insert lo (encodeP (lo+2) n x) = encodeP (lo+1) (n+2) y at h
      have h' : lo ∈ encodeP (lo+1) (n+2) y := by rw [← h]; exact Finset.mem_insert_self _ _
      exact (below_notMem _ _ _ _ (by omega) h').elim
    | inr y =>
      change insert lo (encodeP (lo+2) n x) = insert lo (encodeP (lo+2) n y) at h
      have h' := congrArg (fun A : Finset ℕ => A.erase lo) h
      simp only [Finset.erase_insert (below_notMem (lo+2) lo n x (by omega)), Finset.erase_insert (below_notMem (lo+2) lo n y (by omega))] at h'
      exact congrArg Sum.inr (encode_injective n (lo+2) h')

theorem transport_exact {I : Type} (E : I → Selection) (w : I → ℤ)
    (D : (I → ℂ) → I → ℂ) (j : ℤ) (inj : Function.Injective E)
    (card_eq : ∀ x, ((E x).card : ℤ) = w x)
    (comm : ∀ (f : Cochain) x, D (fun t => f (E t)) x = raw f (E x))
    (hex : Exact w D j) : exactAt (fun A => ∃ x, E x = A) j := by
  classical
  intro f hf hz
  let F : I → ℂ := fun x => f (E x)
  have hF : Homogeneous w j F := by
    intro x hx
    apply hf
    simp [card_eq, hx]
  have hD : ∀ x, D F x = 0 := by
    intro x
    have h := congrFun hz (E x)
    have ok : ∃ t, E t = E x := ⟨x,rfl⟩
    change D (fun t => f (E t)) x = 0
    rw [comm]
    simpa [raw, diff, ok] using h
  obtain ⟨G, hG, hDG⟩ := hex F hF hD
  let g : Cochain := fun A => if h : ∃ x, E x = A then G h.choose else 0
  have hge (x : I) : g (E x) = G x := by
    have ok : ∃ t, E t = E x := ⟨x,rfl⟩
    simp only [g, dif_pos ok]
    exact congrArg G (inj ok.choose_spec)
  refine ⟨g, ?_, ?_⟩
  · intro A hA
    by_cases ha : ∃ x, E x = A
    · obtain ⟨x,rfl⟩ := ha
      rw [hge]
      apply hG
      intro hx
      exact hA ⟨⟨x,rfl⟩, (card_eq x).trans hx⟩
    · simp [g, ha]
  · funext A
    by_cases ha : ∃ x, E x = A
    · obtain ⟨x,rfl⟩ := ha
      have ok : ∃ t, E t = E x := ⟨x,rfl⟩
      have eqG : (fun t => g (E t)) = G := funext hge
      have hraw : diff (fun A => ∃ t, E t = A) g (E x) = raw g (E x) := by simp [diff, raw, ok]
      rw [hraw, ← comm, eqG]
      exact hDG x
    · have hfa := hf A (by simp [ha])
      simp [diff, ha, hfa]

def pathFaces (lo n : ℕ) (S : Selection) : Prop := ∃ t, encodeP lo n t = S
def cycleFaces (lo n : ℕ) (S : Selection) : Prop := ∃ t, encodeC n lo t = S

theorem exactAt_path (lo n : ℕ) (j : ℤ) (hj : ¬ AllowedP n j) : exactAt (pathFaces lo n) j :=
  transport_exact _ _ _ _ (encode_injective n lo) (encode_card n lo) (d_encodeP n lo) (exactP n j hj)

theorem exactAt_cycle (lo n : ℕ) (j : ℤ) (hj : ¬ AllowedC (n+3) j) : exactAt (cycleFaces lo n) j :=
  transport_exact _ _ _ _ (encodeC_injective n lo) (encodeC_card n lo) (d_encodeC n lo) (exactC n j hj)

end HMPUniform
