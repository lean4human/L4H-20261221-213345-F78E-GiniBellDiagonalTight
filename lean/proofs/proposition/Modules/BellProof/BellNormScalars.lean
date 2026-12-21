import Target
import Mathlib

namespace BellDiagonal

theorem maxProbability_spec (p : Fin 4 → ℝ) :
    (∀ i, p i ≤ bellMaxProbability p) ∧ ∃ i, p i = bellMaxProbability p := by
  constructor
  · intro i
    unfold bellMaxProbability
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · unfold bellMaxProbability
    rcases max_choice (max (p 0) (p 1)) (max (p 2) (p 3)) with eq | eq
    · rw [eq]
      rcases max_choice (p 0) (p 1) with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
    · rw [eq]
      rcases max_choice (p 2) (p 3) with h | h
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩

/-- The sum of the absolute values of the proposed partial-transpose eigenvalues. -/
theorem partialTranspose_abs_sum (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    (∑ i, |1 / 2 - p i|) = 1 + max 0 (2 * bellMaxProbability p - 1) := by
  obtain ⟨upper, j, hj⟩ := maxProbability_spec p
  by_cases small : bellMaxProbability p ≤ 1 / 2
  · have heq (i : Fin 4) : |1 / 2 - p i| = 1 / 2 - p i :=
      abs_of_nonneg (sub_nonneg.mpr ((upper i).trans small))
    simp only [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, total, max_eq_left (show 2 * bellMaxProbability p - 1 ≤ 0 by linarith)]
    norm_num
  · have hpivot : 1 / 2 < p j := by rw [hj]; exact lt_of_not_ge small
    have hother (i : Fin 4) (hi : i ≠ j) : p i ≤ 1 / 2 := by
      have pair : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have le := Finset.sum_le_sum_of_subset_of_nonneg pair (fun a _ _ => nonneg a)
      rw [Finset.sum_insert (by simpa using hi), Finset.sum_singleton, total] at le
      linarith
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have ordered (i : Fin 4) (hi : i ∈ Finset.univ.erase j) :
        |1 / 2 - p i| = 1 / 2 - p i :=
      abs_of_nonneg (sub_nonneg.mpr (hother i (Finset.mem_erase.mp hi).1))
    rw [Finset.sum_congr rfl ordered, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      abs_of_neg (show 1 / 2 - p j < 0 by linarith),
      max_eq_right (show 0 ≤ 2 * bellMaxProbability p - 1 by rw [← hj]; linarith)]
    have rest := Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)
    rw [total] at rest
    rw [← hj]
    norm_num
    linarith

end BellDiagonal
