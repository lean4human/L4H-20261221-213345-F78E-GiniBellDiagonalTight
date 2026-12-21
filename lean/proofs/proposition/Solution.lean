import Target
import BellProof.BellSolution

theorem wishpool_solution : wishpool_target_prop := by
  intro p nonneg total
  dsimp
  obtain ⟨concurrence, gini⟩ := BellDiagonal.bellDiagonal_roofs p nonneg total
  obtain ⟨realignmentHigh, realignmentLow⟩ :=
    BellDiagonal.realignment_traceNorm_regimes p nonneg total
  refine ⟨concurrence, BellDiagonal.partialTranspose_traceNorm p nonneg total,
    realignmentHigh, realignmentLow, gini, ?_⟩
  rw [BellDiagonal.lower_function_traceNorms p nonneg total, gini]
  rfl
