import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∃ m : ℕ → ℝ,
    (∀ n : ℕ, 0 < n →
      IsLeast
        ((fun z : ℂ => ‖(∑ k ∈ Finset.range n, z ^ k) / z‖) ''
          {z : ℂ | ‖z - 2‖ ≤ 1})
        (m n)) ∧
    Filter.Tendsto m Filter.atTop (nhds (2 * Real.pi))
