import BellProof.BellBranchBound

namespace BellDiagonal

noncomputable def giniConcurrence (c : ℝ) : ℝ := 1 - Real.sqrt (1 - c^2)

private theorem mul_star (z : ℂ) : z * star z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  change z * (starRingEnd ℂ) z = _
  exact Complex.mul_conj' z

private theorem gram_eigenvalues_sum (C : Coefficients) (normalized : normalizedBranch C) :
    (∑ i, (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues i) = 1 := by
  let h := Matrix.isHermitian_mul_conjTranspose_self C
  have tr := h.trace_eq_sum_eigenvalues
  have trComputed : (C * C.conjTranspose).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mul_star, ← Complex.normSq_eq_norm_sq]
    exact_mod_cast normalized
  rw [trComputed] at tr
  have spectrum : (1 : ℂ) = ∑ i, (h.eigenvalues i : ℂ) := tr
  exact_mod_cast spectrum.symm

private theorem gram_eigenvalues_product (C : Coefficients) :
    (∏ i, (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues i) = ‖C.det‖^2 := by
  let h := Matrix.isHermitian_mul_conjTranspose_self C
  have determinant := h.det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_conjTranspose, mul_star] at determinant
  change (∏ i, h.eigenvalues i) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  exact determinant.symm

private theorem two_level_mass (C : Coefficients) (normalized : normalizedBranch C) :
    let a := (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 0
    let b := (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 1
    a + b = 1 ∧ a * b = ‖C.det‖^2 := by
  dsimp
  exact ⟨by simpa only [Fin.sum_univ_two] using gram_eigenvalues_sum C normalized,
    by simpa only [Fin.prod_univ_two] using gram_eigenvalues_product C⟩

theorem branch_concurrence_mem_Icc (C : Coefficients) (normalized : normalizedBranch C) :
    2 * ‖C.det‖ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨mass, prod⟩ := two_level_mass C normalized
  refine ⟨by positivity, ?_⟩
  have square : (1 : ℝ) - (2 * ‖C.det‖)^2 =
      ((Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 0 -
      (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 1)^2 := by
    linear_combination -mass * ((Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 0 +
      (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues 1 + 1) + 4 * prod
  have nonneg : 0 ≤ 1 - (2 * ‖C.det‖)^2 := square ▸ sq_nonneg _
  nlinarith [norm_nonneg C.det]

theorem pureGini_eq_giniConcurrence (C : Coefficients) (normalized : normalizedBranch C) :
    pureGini C = giniConcurrence (2 * ‖C.det‖) := by
  obtain ⟨mass, prod⟩ := two_level_mass C normalized
  let e := (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues
  have square : (1 : ℝ) - (2 * ‖C.det‖)^2 = (e 0 - e 1)^2 := by
    change (e 0 + e 1 = 1) at mass
    change (e 0 * e 1 = ‖C.det‖^2) at prod
    linear_combination -mass * (e 0 + e 1 + 1) + 4 * prod
  unfold giniConcurrence
  rw [square, Real.sqrt_sq_eq_abs]
  unfold pureGini giniFromSpectrum
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  change (|e 0 - e 1| + |e 1 - e 0|) / 2 = |e 0 - e 1|
  rw [abs_sub_comm (e 1) (e 0)]
  ring

end BellDiagonal
