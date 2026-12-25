module
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.WLOG
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.CongrM

@[expose] public section
open scoped BigOperators
namespace CycleGranular

/-- Coordinates of an exterior monomial in a chosen weight summand
    are indexed by its selected edge set. -/
abbrev Selection := Finset ℕ
abbrev Cochain := Selection → ℂ

noncomputable def signAdd (S : Selection) (e : ℕ) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < e)).card

/-- The finite incidence coboundary on any admissible family of
    selections. Only admissible coefficients are interpreted. -/
noncomputable def diff (ok : Selection → Prop) (f : Cochain) : Cochain :=
  fun S => by
    classical
    exact if ok S then ∑ e ∈ S, signAdd S e * f (S.erase e) else 0

def graded (ok : Selection → Prop) (j : ℤ) (f : Cochain) : Prop :=
  ∀ S, ¬(ok S ∧ (S.card : ℤ) = j) → f S = 0

def exactAt (ok : Selection → Prop) (j : ℤ) : Prop :=
  ∀ f : Cochain, graded ok j f → diff ok f = 0 →
    ∃ g : Cochain, graded ok (j-1) g ∧ diff ok g = f

def granular (ok : Selection → Prop) : Prop :=
  ∃ j : ℤ, ∀ i : ℤ, i ≠ j → exactAt ok i

/-- The cycle has vertices and edges numbered 0,...,n-1.
    Edge e joins e and (e+1) mod n. -/
def cyclicIncidence (n : ℕ) (i e : ℕ) : Prop :=
  e = i ∨ (e + 1) % n = i

noncomputable def degreeIn (n : ℕ) (S : Selection) (i : ℕ) : ℕ :=
  by
    classical
    exact (S.filter (cyclicIncidence n i)).card

/-- An edge set is admissible precisely when the prescribed weight
    leaves 0 or 1 copies of each vertex generator. -/
def cycleAllowed (n : ℕ) (μ : Fin n → ℕ) (S : Selection) : Prop :=
  S ⊆ Finset.range n ∧
    ∀ i : Fin n, degreeIn n S i.val ≤ μ i ∧ μ i ≤ degreeIn n S i.val + 1

/-- Vertex generators appearing in the corresponding exterior monomial.
    In an admissible selection there are exactly μ_i - deg_S(i) copies
    (zero or one) of vertex i. -/
noncomputable def vertexSet (n : ℕ) (μ : Fin n → ℕ) (S : Selection) : Finset (Fin n) :=
  Finset.univ.filter fun i => μ i = degreeIn n S i.val + 1

/-- Total weight; the Chevalley--Eilenberg homological degree is W - |S|. -/
def weightSum (n : ℕ) (μ : Fin n → ℕ) : ℤ :=
  ∑ i, (μ i : ℤ)

/-- The actual CE incidence signs when all edge generators precede
    all vertex generators, and the vertex generators have increasing order.
    For the seam (edge n-1 joining 0,n-1), between selected endpoints the
    number of selected vertex generators is W - 2|S| - 2. Its parity is W.
    Changing the orientation of the seam by (-1)^W is a basis
    choice in this fixed-weight summand. With this orientation every
    incidence is the signAdd used in diff. -/
def ceGraded (n : ℕ) (μ : Fin n → ℕ) (p : ℤ) (f : Cochain) : Prop :=
  graded (cycleAllowed n μ) (weightSum n μ - p) f

/-- Full exterior contraction sign for an incoming edge e.
    For e<n-1 its endpoints are e and e+1; for the seam, 0 and n-1.
    The input edge set is S.erase e. -/
noncomputable def ceSign (n : ℕ) (μ : Fin n → ℕ) (S : Selection) (e : ℕ) : ℂ :=
  let lo := min e ((e+1)%n)
  let hi := max e ((e+1)%n)
  let between := (vertexSet n μ (S.erase e)).filter (fun i => lo < i.val ∧ i.val < hi)
  (-1 : ℂ) ^ between.card * signAdd S e

noncomputable def ceDiff (n : ℕ) (μ : Fin n → ℕ) (f : Cochain) : Cochain :=
  fun S => by
    classical
    exact if cycleAllowed n μ S then
      ∑ e ∈ S, if cycleAllowed n μ (S.erase e) then
        ceSign n μ S e * f (S.erase e) else 0
      else 0

def ceExactAt (n : ℕ) (μ : Fin n → ℕ) (p : ℤ) : Prop :=
  ∀ f : Cochain, ceGraded n μ p f →
    ceDiff n μ f = 0 →
    ∃ g : Cochain, ceGraded n μ (p + 1) g ∧
      ceDiff n μ g = f

/-- Hanlon--Moon--Park, Conjecture 6.3 (arXiv:2612.37901v1).
    Every simple cycle, and every vertex weight of its CE complex over ℂ,
    has homology supported in at most one homological rank. Here the
    exterior chain basis of the fiber is parametrized by its edge sets. -/
def cycleGranularStatement : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (μ : Fin n → ℕ),
    ∃ p : ℤ, ∀ q : ℤ, q ≠ p → ceExactAt n μ q


/-- Hanlon–Moon–Park Conjecture 6.3 (arXiv:2612.37901v1).
The statement is the exactness characterization of homology being zero
in every degree other than possibly p. All finite simple cycles and
all vertex weights over ℂ are included. The only deliberate proof hole
is the theorem below, as required by the Challenge/Solution protocol. -/
theorem cycle_granular :
    ∀ (n : ℕ) (_ : 3 ≤ n) (μ : Fin n → ℕ),
      ∃ p : ℤ, ∀ q : ℤ, q ≠ p → ceExactAt n μ q := by
  sorry

end CycleGranular
