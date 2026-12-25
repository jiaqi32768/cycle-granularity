module
public import CycleGranularity.Main

@[expose] public section
namespace CycleGranular

theorem cycle_granular :
    ∀ (n : ℕ) (_ : 3 ≤ n) (μ : Fin n → ℕ),
      ∃ p : ℤ, ∀ q : ℤ, q ≠ p → ceExactAt n μ q := by
  exact cycle_granular_proof

end CycleGranular
