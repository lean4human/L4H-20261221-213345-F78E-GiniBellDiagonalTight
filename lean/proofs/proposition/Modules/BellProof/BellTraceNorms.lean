import BellProof.BellBlockNorm
import BellProof.BellSaturationScalars

namespace BellDiagonal

private theorem sum_abs_blockValues (a b c d : ℝ) :
    (∑ i, |blockValues a b c d i|) =
      |a + c| + |a - c| + (|b + d| + |b - d|) := by
  norm_num [blockValues, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem partialTranspose_traceNorm (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    rectangularTraceNorm (partialTransposeA (bellDiagonalState p)) =
      1 + max 0 (2 * bellMaxProbability p - 1) := by
  rw [← partialTranspose_abs_sum p nonneg total, partialTranspose_blocks]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub]
  have two : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  simp only [two, ← Complex.ofReal_div]
  rw [rectangularTraceNorm_blocks, sum_abs_blockValues, Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at total
  rw [show (p 0 + p 1) / 2 + (p 2 - p 3) / 2 = 1 / 2 - p 3 by linarith,
    show (p 0 + p 1) / 2 - (p 2 - p 3) / 2 = 1 / 2 - p 2 by linarith,
    show (p 2 + p 3) / 2 + (p 0 - p 1) / 2 = 1 / 2 - p 1 by linarith,
    show (p 2 + p 3) / 2 - (p 0 - p 1) / 2 = 1 / 2 - p 0 by linarith]
  ring

theorem realignment_traceNorm_eq_scalar (p : Fin 4 → ℝ) (total : (∑ i, p i) = 1) :
    rectangularTraceNorm (realignment (bellDiagonalState p)) = realignment_abs_sum p := by
  rw [realignment_blocks]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub]
  have two : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  simp only [two, ← Complex.ofReal_div]
  rw [rectangularTraceNorm_blocks, sum_abs_blockValues]
  rw [Fin.sum_univ_four] at total
  rw [show (p 0 + p 1) / 2 + (p 2 + p 3) / 2 = 1 / 2 by linarith,
    show (p 0 + p 1) / 2 - (p 2 + p 3) / 2 = (p 0 + p 1 - p 2 - p 3) / 2 by ring,
    show (p 0 - p 1) / 2 + (p 2 - p 3) / 2 = (p 0 - p 1 + p 2 - p 3) / 2 by ring,
    show (p 0 - p 1) / 2 - (p 2 - p 3) / 2 = (p 0 - p 1 - p 2 + p 3) / 2 by ring]
  simp only [realignment_abs_sum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem realignment_traceNorm_regimes (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    let re := rectangularTraceNorm (realignment (bellDiagonalState p))
    (1 / 2 < bellMaxProbability p → re = 2 * bellMaxProbability p) ∧
    (bellMaxProbability p ≤ 1 / 2 → re ≤ 1) := by
  dsimp
  rw [realignment_traceNorm_eq_scalar p total]
  exact realignment_abs_sum_regimes p nonneg total

theorem lower_function_traceNorms (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    let ρ := bellDiagonalState p
    giniLowerFunction 2 (max (rectangularTraceNorm (partialTransposeA ρ))
      (rectangularTraceNorm (realignment ρ))) =
      1 - Real.sqrt (1 - (max 0 (2 * bellMaxProbability p - 1))^2) := by
  dsimp
  rw [partialTranspose_traceNorm p nonneg total, ← partialTranspose_abs_sum p nonneg total,
    realignment_traceNorm_eq_scalar p total]
  exact lower_function_scalar p nonneg total

end BellDiagonal
