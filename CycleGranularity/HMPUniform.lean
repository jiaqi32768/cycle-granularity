module
public import Std

@[expose] public section
namespace HMPUniform
universe u

/-- The proof uses only these elementary identities of an abelian
additive group. Instantiated by the ordinary additive operations on ℂ
in HMPUniformSets; this module itself needs only Lean's standard library. -/
class SignedCoeff (K : Type u) [Zero K] [Neg K] [Sub K] : Prop where
  sub_zero (x : K) : x - 0 = x
  zero_sub (x : K) : 0 - x = -x
  sub_self (x : K) : x - x = 0
  neg_zero : -(0 : K) = 0
  of_sub_zero {a b : K} : a - b = 0 → a = b
  interchange (a b c d : K) : (a-b)-(c-d) = (a-c)-(b-d)
  recover (a b : K) : a - -(b-a) = b

open SignedCoeff
attribute [simp] SignedCoeff.sub_self SignedCoeff.sub_zero SignedCoeff.neg_zero

/-- Independent subsets of the path on n vertices, recursively encoded by the
absence/presence of their leftmost vertex. In the present case the next
vertex is forced absent. -/
def P : Nat → Type
  | 0 => Unit
  | 1 => Bool
  | n+2 => P (n+1) ⊕ P n

def prepend0 : (n : Nat) → P n → P (n+1)
  | 0, _ => false
  | _+1, x => .inl x

def wt : (n : Nat) → P n → Int
  | 0, _ => 0
  | 1, false => 0
  | 1, true => 1
  | n+2, .inl x => wt (n+1) x
  | n+2, .inr x => 1 + wt n x

@[simp] theorem wt_prepend0 (n : Nat) (x : P n) :
    wt (n+1) (prepend0 n x) = wt n x := by
  cases n <;> rfl

/-- Standard signed face-deletion coboundary in increasing vertex order.
When the leading bit is one, deleting this vertex contributes with sign +
and all later deletions have their signs reversed. -/
def d {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] : (n : Nat) → (P n → K) → P n → K
  | 0, _, _ => 0
  | 1, _, false => 0
  | 1, f, true => f false
  | n+2, f, .inl x => d (n+1) (fun t => f (.inl t)) x
  | n+2, f, .inr x => f (.inl (prepend0 n x)) - d n (fun t => f (.inr t)) x

@[simp] theorem d_prepend0 {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K]
    (n : Nat) (f : P (n+1) → K) (x : P n) :
    d (n+1) f (prepend0 n x) = d n (fun t => f (prepend0 n t)) x := by
  cases n <;> rfl

theorem d_zero {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (n : Nat) (x : P n), d n (fun _ => (0 : K)) x = 0
  | 0, _ => rfl
  | 1, x => by cases x <;> rfl
  | n+2, .inl x => d_zero (n+1) x
  | n+2, .inr x => by simp only [d, d_zero, sub_zero]

theorem d_sub {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (n : Nat) (f g : P n → K) (x : P n),
      d n (fun t => f t - g t) x = d n f x - d n g x
  | 0, _, _, _ => by simp [d]
  | 1, _, _, x => by cases x <;> simp [d]
  | n+2, f, g, .inl x => d_sub (n+1) (fun t => f (.inl t)) (fun t => g (.inl t)) x
  | n+2, f, g, .inr x => by
    simp only [d, d_sub]; apply interchange

theorem d_neg {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] (n : Nat) (f : P n → K) (x : P n) :
    d n (fun t => -f t) x = -d n f x := by
  simpa only [zero_sub, d_zero] using d_sub n (fun _ => (0 : K)) f x

def Homogeneous {I : Type} {K : Type u} [Zero K] (weight : I → Int) (j : Int) (f : I → K) : Prop :=
  ∀ t, weight t ≠ j → f t = 0

def Exact {I : Type} {K : Type u} [Zero K] (weight : I → Int) (D : (I → K) → I → K) (j : Int) : Prop :=
  ∀ f, Homogeneous weight j f → (∀ x, D f x = 0) →
    ∃ g, Homogeneous weight (j-1) g ∧ ∀ x, D g x = f x

def AllowedP (n : Nat) (j : Int) : Prop := (n : Int) = 3*j ∨ (n : Int)+1 = 3*j
def AllowedC (n : Nat) (j : Int) : Prop := (n : Int) ≤ 3*j+1 ∧ 3*j ≤ (n : Int)+1

theorem exactP {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (n : Nat) (j : Int), ¬ AllowedP n j → Exact (wt n) (d (K := K) n) j
  | 0, j, hj => by
    intro f hf _
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    intro x
    apply Eq.symm; apply hf x
    simp only [wt]
    unfold AllowedP at hj
    omega
  | 1, j, _ => by
    intro f hf hz
    let g : P 1 → K := fun | false => f true | true => 0
    refine ⟨g, ?_, ?_⟩
    · intro x hx
      cases x with
      | false => apply hf true; simp [wt] at hx ⊢; omega
      | true => rfl
    · intro x
      cases x with
      | false => exact (hz true).symm
      | true => rfl
  | 2, j, hj => by
    intro f hf hz
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    have hn : (1 : Int) ≠ j := by unfold AllowedP at hj; omega
    intro x
    rw [d_zero]
    cases x with
    | inl t =>
      cases t with
      | false => exact (hz (.inl true)).symm
      | true => exact (hf (.inl true) hn).symm
    | inr t => exact (hf (.inr t) (by simpa [wt] using hn)).symm
  | n+3, j, hj => by
    intro f hf hz
    let a : P (n+1) → K := fun t => f (.inl (.inl t))
    let b : P n → K := fun t => f (.inl (.inr t))
    let c : P (n+1) → K := fun t => f (.inr t)
    have hc : ∀ t, d (n+1) c t = a t := by
      intro t
      have h := hz (.inr t)
      change a t - d (n+1) c t = 0 at h
      exact (of_sub_zero h).symm
    have hb : ∀ t, d n b t = a (prepend0 n t) := by
      intro t
      have h := hz (.inl (.inr t))
      change a (prepend0 n t) - d n b t = 0 at h
      exact (of_sub_zero h).symm
    let z : P n → K := fun t => b t - c (prepend0 n t)
    have hzh : Homogeneous (wt n) (j-1) z := by
      intro t ht
      have h1 := hf (.inl (.inr t))
      have h2 := hf (.inr (prepend0 n t))
      change (1 + wt n t ≠ j) → b t = 0 at h1
      change (1 + wt (n+1) (prepend0 n t) ≠ j) → c (prepend0 n t) = 0 at h2
      simp only [wt_prepend0] at h2
      simp only [z, h1 (by omega), h2 (by omega), sub_zero]
    have hzc : ∀ t, d n z t = 0 := by
      intro t
      change d n (fun s => b s - c (prepend0 n s)) t = 0
      rw [d_sub, hb, ← d_prepend0, hc, sub_self]
    have hj' : ¬ AllowedP n (j-1) := by
      unfold AllowedP at hj ⊢; omega
    obtain ⟨v, vh, hv⟩ := exactP n (j-1) hj' z hzh hzc
    let g : P (n+3) → K := fun
      | .inl (.inl t) => c t
      | .inl (.inr t) => -v t
      | .inr _ => 0
    refine ⟨g, ?_, ?_⟩
    · intro t ht
      cases t with
      | inr _ => rfl
      | inl t =>
        cases t with
        | inl t =>
          apply hf (.inr t)
          change wt (n+1) t ≠ j - 1 at ht
          change 1 + wt (n+1) t ≠ j
          omega
        | inr t =>
          change 1 + wt n t ≠ j - 1 at ht
          change -v t = 0
          rw [vh t (by omega), neg_zero]
    · intro t
      cases t with
      | inr t =>
        change c t - d (n+1) (fun _ => 0) t = c t
        rw [d_zero, sub_zero]
      | inl t =>
        cases t with
        | inl t => exact hc t
        | inr t =>
          change c (prepend0 n t) - d n (fun s => -v s) t = b t
          rw [d_neg, hv]
          dsimp [z]; apply recover

/-- Extend a path to the right by a forced unoccupied vertex. -/
def snoc0 : (n : Nat) → P n → P (n+1)
  | 0, _ => false
  | 1, false => .inl false
  | 1, true => .inr ()
  | n+2, .inl t => .inl (snoc0 (n+1) t)
  | n+2, .inr t => .inr (snoc0 n t)

@[simp] theorem snoc0_prepend0 (n : Nat) (t : P n) :
    snoc0 (n+1) (prepend0 n t) = prepend0 (n+1) (snoc0 n t) := by
  cases n <;> rfl

@[simp] theorem wt_snoc0 : ∀ (n : Nat) (t : P n), wt (n+1) (snoc0 n t) = wt n t
  | 0, _ => rfl
  | 1, false => rfl
  | 1, true => rfl
  | n+2, .inl t => wt_snoc0 (n+1) t
  | n+2, .inr t => by simp only [snoc0, wt, wt_snoc0]

theorem d_snoc0 {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] :
    ∀ (n : Nat) (f : P (n+1) → K) (t : P n),
    d (n+1) f (snoc0 n t) = d n (fun s => f (snoc0 n s)) t
  | 0, _, _ => rfl
  | 1, _, false => rfl
  | 1, _, true => by simp [snoc0, d, prepend0]
  | n+2, f, .inl t => d_snoc0 (n+1) (fun s => f (.inl s)) t
  | n+2, f, .inr t => by
    simp only [snoc0, d, d_snoc0, snoc0_prepend0]

def pad (n : Nat) (t : P n) : P (n+2) := prepend0 (n+1) (snoc0 n t)

@[simp] theorem wt_pad (n : Nat) (t : P n) : wt (n+2) (pad n t) = wt n t := by
  simp [pad]

theorem d_pad {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] (n : Nat) (f : P (n+2) → K) (t : P n) :
    d (n+2) f (pad n t) = d n (fun s => f (pad n s)) t := by
  unfold pad
  rw [d_prepend0, d_snoc0]

/-- Independent bit-states on a cycle of n+3 vertices, decomposed by the
first bit. The part remaining after an occupied start skips both neighbors. -/
def C (n : Nat) := P (n+2) ⊕ P n

def cwt (n : Nat) : C n → Int
  | .inl x => wt (n+2) x
  | .inr x => 1 + wt n x

def dc {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] (n : Nat) (f : C n → K) : C n → K
  | .inl x => d (n+2) (fun s => f (.inl s)) x
  | .inr x => f (.inl (pad n x)) - d n (fun s => f (.inr s)) x

theorem exactC {K : Type u} [Zero K] [Neg K] [Sub K] [SignedCoeff K] (n : Nat) (j : Int)
    (hj : ¬ AllowedC (n+3) j) : Exact (cwt n) (dc (K := K) n) j := by
  intro f hf hz
  let a : P (n+2) → K := fun t => f (.inl t)
  let b : P n → K := fun t => f (.inr t)
  have hha : Homogeneous (wt (n+2)) j a := fun t => hf (.inl t)
  have hda : ∀ t, d (n+2) a t = 0 := fun t => hz (.inl t)
  have hjA : ¬ AllowedP (n+2) j := by
    unfold AllowedP; unfold AllowedC at hj; omega
  obtain ⟨u, hu, du⟩ := exactP (n+2) j hjA a hha hda
  have db : ∀ t, d n b t = a (pad n t) := by
    intro t
    exact (of_sub_zero (hz (.inr t))).symm
  let z : P n → K := fun t => b t - u (pad n t)
  have hzj : Homogeneous (wt n) (j-1) z := by
    intro t ht
    have hb' : b t = 0 := hf (.inr t) (by change 1 + wt n t ≠ j; omega)
    have hu' : u (pad n t) = 0 := hu _ (by simpa only [wt_pad] using ht)
    simp [z, hb', hu']
  have hdz : ∀ t, d n z t = 0 := by
    intro t
    change d n (fun s => b s - u (pad n s)) t = 0
    rw [d_sub, db, ← d_pad, du, sub_self]
  have hjB : ¬ AllowedP n (j-1) := by
    unfold AllowedP; unfold AllowedC at hj; omega
  obtain ⟨v, hv, dv⟩ := exactP n (j-1) hjB z hzj hdz
  let g : C n → K := fun
    | .inl t => u t
    | .inr t => -v t
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    cases x with
    | inl t => exact hu t hx
    | inr t =>
      change 1 + wt n t ≠ j-1 at hx
      change -v t = 0
      rw [hv t (by omega), neg_zero]
  · intro x
    cases x with
    | inl t => exact du t
    | inr t =>
      change u (pad n t) - d n (fun t => -v t) t = b t
      rw [d_neg, dv]
      dsimp [z]; apply recover

end HMPUniform
