import BellProof.BellExpectation
import BellProof.BellNormScalars

namespace BellDiagonal

theorem bellBranch_normalized (j : Fin 4) : normalizedBranch (bellBranch j) := by
  have factor : (1 / (Real.sqrt 2 : ℂ)) = invRoot := rfl
  fin_cases j <;>
    norm_num [normalizedBranch, Fin.sum_univ_two, bellBranch, factor, Complex.normSq_mul,
      normSq_invRoot]

theorem concurrenceCosts_bell_nonempty (p : Fin 4 → ℝ) (nonneg : ∀ j, 0 ≤ p j)
    (total : (∑ j, p j) = 1) : (concurrenceCosts (bellDiagonalState p)).Nonempty := by
  refine ⟨∑ j, p j * (2 * ‖(bellBranch j).det‖), ?_⟩
  exact ⟨4, p, bellBranch, nonneg, total, bellBranch_normalized, fun _ _ => rfl, rfl⟩

theorem bellDiagonal_le_cost (p : Fin 4 → ℝ) {cost : ℝ}
    (admitted : cost ∈ concurrenceCosts (bellDiagonalState p)) :
    max 0 (2 * bellMaxProbability p - 1) ≤ cost := by
  obtain ⟨n,w,C,nonneg,total,normalized,mixes,eqCost⟩ := admitted
  rw [eqCost]
  apply max_le
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (by positivity))
  obtain ⟨_, j, hj⟩ := maxProbability_spec p
  rw [← hj]
  have hs :
      (∑ i, w i * (2 * Complex.normSq (bellCoordinate (C i) j) - 1)) ≤
      ∑ i, w i * (2 * ‖(C i).det‖) :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (pureConcurrence_ge_coordinate (C i) (normalized i) j)
        (nonneg i))
  have sum_eq :
      (∑ i, w i * (2 * Complex.normSq (bellCoordinate (C i) j) - 1)) =
        2 * p j - 1 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, total, Finset.sum_congr rfl
      (fun i _ => show w i * (2 * Complex.normSq (bellCoordinate (C i) j)) =
        2 * (w i * Complex.normSq (bellCoordinate (C i) j)) by ring),
      ← Finset.mul_sum, ensemble_coordinate_mass p w C mixes j]
  rwa [sum_eq] at hs

/-- A lower bound for every ensemble in the target, then for its infimum. -/
theorem bellDiagonal_le_concurrence (p : Fin 4 → ℝ) (nonneg : ∀ j, 0 ≤ p j)
    (total : (∑ j, p j) = 1) :
    max 0 (2 * bellMaxProbability p - 1) ≤ twoQubitConcurrence (bellDiagonalState p) :=
  le_csInf (concurrenceCosts_bell_nonempty p nonneg total) (fun _ => bellDiagonal_le_cost p)

end BellDiagonal
