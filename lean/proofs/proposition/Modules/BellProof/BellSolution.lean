import BellProof.BellGiniLower
import BellProof.BellTraceNorms
import BellProof.BellTwirl

namespace BellDiagonal

theorem bellDiagonal_roofs (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    let conc := max 0 (2 * bellMaxProbability p - 1)
    twoQubitConcurrence (bellDiagonalState p) = conc ∧
      mixedGini (bellDiagonalState p) = giniConcurrence conc := by
  let conc := max 0 (2 * bellMaxProbability p - 1)
  let w : Fin 4 → ℝ := fun _ => 1/4
  have w0 (i : Fin 4) : 0 ≤ w i := by norm_num [w]
  have w1 : (∑ i, w i) = 1 := by norm_num [w, Fin.sum_univ_four]
  obtain ⟨C, normalized, mixes, exactCost⟩ := optimal_bell_ensemble p nonneg total
  have concMem : conc ∈ concurrenceCosts (bellDiagonalState p) := by
    refine ⟨4,w,C,w0,w1,normalized,mixes,?_⟩
    simp_rw [exactCost]
    rw [← Finset.sum_mul, w1, one_mul]
  have giniMem : giniConcurrence conc ∈ giniEnsembleCosts (bellDiagonalState p) := by
    refine ⟨4,w,C,w0,w1,normalized,mixes,?_⟩
    simp_rw [pureGini_eq_giniConcurrence _ (normalized _), exactCost]
    rw [← Finset.sum_mul, w1, one_mul]
  exact ⟨le_antisymm (csInf_le ⟨conc, fun _ => bellDiagonal_le_cost p⟩ concMem)
      (bellDiagonal_le_concurrence p nonneg total),
    le_antisymm (csInf_le ⟨giniConcurrence conc, fun _ => bellDiagonal_gini_le_cost p⟩ giniMem)
      (bellDiagonal_gini_lower p nonneg total)⟩

end BellDiagonal
