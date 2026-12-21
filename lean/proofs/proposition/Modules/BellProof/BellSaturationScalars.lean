import BellProof.BellRealignment

namespace BellDiagonal

theorem combined_norm_scalar (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    max (∑ i, |1 / 2 - p i|) (realignment_abs_sum p) =
      1 + max 0 (2 * bellMaxProbability p - 1) := by
  rw [partialTranspose_abs_sum p nonneg total]
  apply max_eq_left
  obtain ⟨entangled,separable⟩ := realignment_abs_sum_regimes p nonneg total
  by_cases low : bellMaxProbability p ≤ 1 / 2
  · rw [max_eq_left (show 2 * bellMaxProbability p - 1 ≤ 0 by linarith), add_zero]
    exact separable low
  · rw [entangled (lt_of_not_ge low), max_eq_right (show 0 ≤ 2 * bellMaxProbability p - 1 by linarith)]
    linarith

theorem lower_function_scalar (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    giniLowerFunction 2 (max (∑ i, |1 / 2 - p i|) (realignment_abs_sum p)) =
      1 - Real.sqrt (1 - (max 0 (2 * bellMaxProbability p - 1))^2) := by
  rw [combined_norm_scalar p nonneg total]
  unfold giniLowerFunction
  norm_num

end BellDiagonal
