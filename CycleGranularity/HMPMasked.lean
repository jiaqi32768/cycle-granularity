module
public import CycleGranularity.HMPUniform

@[expose] public section
namespace HMPUniform
namespace Mask
universe u
open SignedCoeff

/-- Independent states of an ordered path after any subset of sites is blocked:
false = never selectable; true = available subject to neighbor exclusion. -/
def P : List Bool → Type
  | [] => Unit
  | false :: r => P r
  | [true] => Bool
  | true :: b :: r => P (b::r) ⊕ P r

def prepend (b : Bool) (r : List Bool) : P r → P (b::r) := by
  cases b with
  | false => exact id
  | true =>
    cases r with
    | nil => exact fun _ => false
    | cons a r => exact Sum.inl

def w : (r : List Bool) → P r → Int
  | [], _ => 0
  | false::r, t => w r t
  | [true], false => 0
  | [true], true => 1
  | true::b::r, .inl t => w (b::r) t
  | true::_::r, .inr t => 1+w r t

@[simp] theorem w_prepend (b : Bool) (r : List Bool) (t : P r) :
    w (b::r) (prepend b r t) = w r t := by
  cases b <;> cases r <;> rfl

def D {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    (r : List Bool) → (P r → K) → P r → K
  | [], _, _ => 0
  | false::r, f, t => D r f t
  | [true], _, false => 0
  | [true], f, true => f false
  | true::b::r, f, .inl t => D (b::r) (fun t => f (.inl t)) t
  | true::b::r, f, .inr t => f (.inl (prepend b r t)) - D r (fun t => f (.inr t)) t

@[simp] theorem D_prepend {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K]
    (b : Bool) (r : List Bool) (f : P (b::r) → K) (t : P r) :
    D (b::r) f (prepend b r t) = D r (fun t => f (prepend b r t)) t := by
  cases b <;> cases r <;> rfl

theorem D_zero {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (r : List Bool) (t : P r), D r (fun _ => (0 : K)) t = 0
  | [], _ => rfl
  | false::r, t => D_zero r t
  | [true], false => rfl
  | [true], true => rfl
  | true::b::r, .inl t => D_zero (b::r) t
  | true::_::r, .inr t => by simp only [D, D_zero, sub_zero]

theorem D_sub {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (r : List Bool) (f g : P r → K) (x : P r),
      D r (fun t => f t - g t) x = D r f x - D r g x
  | [], _, _, _ => by simp [D]
  | false::r, f, g, t => D_sub r f g t
  | [true], _, _, false => by simp [D]
  | [true], _, _, true => rfl
  | true::b::r, f, g, .inl x => D_sub (b::r) (fun t => f (.inl t)) (fun t => g (.inl t)) x
  | true::_::r, f, g, .inr x => by simp only [D, D_sub]; apply interchange

theorem D_neg {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K]
    (r : List Bool) (f : P r → K) (x : P r) :
    D r (fun t => -f t) x = -D r f x := by
  simpa only [zero_sub, D_zero] using D_sub r (fun _ => (0 : K)) f x

/-- A choice of a possible non-exact degree, not a claim that this degree
has nonzero cohomology when the masked path is contractible. -/
def pivot : List Bool → Int
  | [] => 0
  | false::r => pivot r
  | [true] => 0
  | true::false::_ => 0
  | [true,true] => 1
  | true::true::_::r => pivot r+1

theorem exactP {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (r : List Bool) (j : Int), j ≠ pivot r → Exact (w r) (D (K := K) r) j
  | [], j, hj => by
    intro f hf _; refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    intro t; apply Eq.symm; apply hf t; exact Ne.symm hj
  | false::r, j, hj => exactP r j hj
  | [true], j, _ => by
    intro f hf hz
    let g : P [true] → K := fun | false => f true | true => 0
    refine ⟨g, ?_, ?_⟩
    · intro x hx; cases x with
      | false => apply hf true; simp [w] at hx ⊢; omega
      | true => rfl
    · intro x; cases x with
      | false => exact (hz true).symm
      | true => rfl
  | true::false::r, j, _ => by
    intro f hf hz
    let c : P r → K := fun t => f (.inr t)
    let g : P (true::false::r) → K := fun | .inl t => c t | .inr _ => 0
    refine ⟨g, ?_, ?_⟩
    · intro x hx; cases x with
      | inl t =>
        apply hf (.inr t)
        change w r t ≠ j-1 at hx
        change 1 + w r t ≠ j; omega
      | inr _ => rfl
    · intro x; cases x with
      | inl t =>
        have h := hz (.inr t)
        change f (.inl t) - D r c t = 0 at h
        exact (of_sub_zero h).symm
      | inr t =>
        change c t - D r (fun _ => 0) t = c t
        simp [D_zero]
  | [true,true], j, hj => by
    intro f hf hz; refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    have hn : (1:Int) ≠ j := Ne.symm hj
    intro x; rw [D_zero]
    cases x with
    | inl t =>
      cases t with
      | false => exact (hz (.inl true)).symm
      | true => exact (hf (.inl true) hn).symm
    | inr t => exact (hf (.inr t) (by simpa [w] using hn)).symm
  | true::true::b::r, j, hj => by
    intro f hf hz
    let a : P (b::r) → K := fun t => f (.inl (.inl t))
    let v : P r → K := fun t => f (.inl (.inr t))
    let c : P (b::r) → K := fun t => f (.inr t)
    have dc : ∀ t, D (b::r) c t = a t := by
      intro t; have h := hz (.inr t)
      change a t - D (b::r) c t = 0 at h
      exact (of_sub_zero h).symm
    have dv : ∀ t, D r v t = a (prepend b r t) := by
      intro t; have h := hz (.inl (.inr t))
      change a (prepend b r t) - D r v t = 0 at h
      exact (of_sub_zero h).symm
    let z : P r → K := fun t => v t - c (prepend b r t)
    have hzh : Homogeneous (w r) (j-1) z := by
      intro t ht
      have h1 := hf (.inl (.inr t))
      have h2 := hf (.inr (prepend b r t))
      change (1 + w r t ≠ j) → v t = 0 at h1
      change (1 + w (b::r) (prepend b r t) ≠ j) → c (prepend b r t) = 0 at h2
      simp only [w_prepend] at h2
      simp only [z, h1 (by omega), h2 (by omega), sub_zero]
    have hzc : ∀ t, D r z t = 0 := by
      intro t; change D r (fun s => v s - c (prepend b r s)) t = 0
      rw [D_sub, dv, ← D_prepend, dc, sub_self]
    have hj' : j-1 ≠ pivot r := by change j ≠ pivot r+1 at hj; omega
    obtain ⟨u, hu, du⟩ := exactP r (j-1) hj' z hzh hzc
    let g : P (true::true::b::r) → K := fun
      | .inl (.inl t) => c t
      | .inl (.inr t) => -u t
      | .inr _ => 0
    refine ⟨g, ?_, ?_⟩
    · intro t ht; cases t with
      | inr _ => rfl
      | inl t =>
        cases t with
        | inl t =>
          apply hf (.inr t)
          change w (b::r) t ≠ j - 1 at ht
          change 1 + w (b::r) t ≠ j; omega
        | inr t =>
          change 1 + w r t ≠ j - 1 at ht; change -u t = 0
          rw [hu t (by omega), neg_zero]
    · intro t; cases t with
      | inr t =>
        change c t - D (b::r) (fun _ => 0) t = c t
        rw [D_zero, sub_zero]
      | inl t =>
        cases t with
        | inl t => exact dc t
        | inr t =>
          change c (prepend b r t) - D r (fun s => -u s) t = v t
          rw [D_neg, du]; dsimp [z]; apply recover

/-- Forget the forbidden bits, preserving both the occupied positions and
the signed differential; arbitrary masking thus needs no separate sign model. -/
def forget : (r : List Bool) → P r → HMPUniform.P r.length
  | [], _ => ()
  | false::r, t => HMPUniform.prepend0 r.length (forget r t)
  | [true], t => t
  | true::b::r, .inl t => .inl (forget (b::r) t)
  | true::_::r, .inr t => .inr (forget r t)

@[simp] theorem forget_prepend (b : Bool) (r : List Bool) (t : P r) :
    forget (b::r) (prepend b r t) = HMPUniform.prepend0 r.length (forget r t) := by
  cases b <;> cases r <;> rfl

theorem forget_inj : (r : List Bool) → ∀ {x y : P r}, forget r x = forget r y → x = y
  | [], x, y, _ => by cases x; cases y; rfl
  | [false], x, y, _ => by cases x; cases y; rfl
  | false::b::r, x, y, h => forget_inj (b::r) (Sum.inl.inj h)
  | [true], _, _, h => h
  | true::b::r, .inl x, .inl y, h => congrArg Sum.inl (forget_inj (b::r) (Sum.inl.inj h))
  | true::_::r, .inr x, .inr y, h => congrArg Sum.inr (forget_inj r (Sum.inr.inj h))
  | true::_::_, .inl _, .inr _, h => by contradiction
  | true::_::_, .inr _, .inl _, h => by contradiction

theorem forget_weight : (r : List Bool) → (x : P r) → HMPUniform.wt r.length (forget r x) = w r x
  | [], _ => rfl
  | false::r, t => by
    change HMPUniform.wt (r.length+1) (HMPUniform.prepend0 r.length _) = w r t
    rw [HMPUniform.wt_prepend0]; exact forget_weight r t
  | [true], false => rfl
  | [true], true => rfl
  | true::b::r, .inl t => forget_weight (b::r) t
  | true::_::r, .inr t => congrArg (1+·) (forget_weight r t)

theorem forget_comm {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (r : List Bool) (f : HMPUniform.P r.length → K) (t : P r),
    D r (fun x => f (forget r x)) t = HMPUniform.d r.length f (forget r t)
  | [], _, _ => rfl
  | false::r, f, t => by
    change D r (fun x => f (HMPUniform.prepend0 r.length (forget r x))) t =
      HMPUniform.d (r.length+1) f (HMPUniform.prepend0 r.length (forget r t))
    rw [HMPUniform.d_prepend0]; exact forget_comm r (fun x => f (HMPUniform.prepend0 r.length x)) t
  | [true], _, false => rfl
  | [true], _, true => rfl
  | true::b::r, f, .inl t => forget_comm (b::r) (fun x => f (.inl x)) t
  | true::b::r, f, .inr t => by
    change f (.inl (forget (b::r) (prepend b r t))) - D r (fun x => f (.inr (forget r x))) t =
      f (.inl (HMPUniform.prepend0 r.length (forget r t))) - HMPUniform.d r.length (fun x => f (.inr x)) (forget r t)
    rw [forget_prepend, forget_comm r (fun x => f (.inr x))]

end Mask
end HMPUniform
