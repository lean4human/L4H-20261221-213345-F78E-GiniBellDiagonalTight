import BellProof.BellBlocks

namespace BellDiagonal

def blockValues (a b c d : ℝ) (j : Index) : ℝ :=
  if j.1 = 0 then
    if j.2 = 0 then a + c else a - c
  else
    if j.2 = 0 then b + d else b - d

private def basis : Matrix Index Index ℂ :=
  fun i j =>
    if (i.1 = i.2) ↔ j.1 = 0 then
      if j.2 = 0 ∨ i.1 = 0 then 1 else -1
    else 0

private noncomputable def dual : Matrix Index Index ℂ := (1 / 2 : ℂ) • basis.transpose

private theorem basis_dual : basis * dual = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      basis, dual, Matrix.one_apply, Matrix.smul_apply]

private theorem dual_basis : dual * basis = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      basis, dual, Matrix.one_apply, Matrix.smul_apply]

private theorem blocks_conjTranspose (a b c d : ℝ) :
    (blocks a b c d).conjTranspose = blocks a b c d := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [blocks, Matrix.conjTranspose_apply]

private theorem blocks_mul_basis (a b c d : ℝ) :
    blocks a b c d * basis =
      basis * Matrix.diagonal (fun i => (blockValues a b c d i : ℂ)) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      blocks, basis, blockValues] <;> ring

private theorem gram_charpoly (a b c d : ℝ) :
    ((blocks a b c d) * (blocks a b c d).conjTranspose).charpoly =
      (Matrix.diagonal (fun i => (((blockValues a b c d i)^2 : ℝ) : ℂ))).charpoly := by
  let M := blocks a b c d
  let D := Matrix.diagonal (fun i => (blockValues a b c d i : ℂ))
  have h : M * basis = basis * D := blocks_mul_basis a b c d
  have factored : M * M = basis * (D * D) * dual := by
    calc
      M * M = (M * M * basis) * dual := by rw [mul_assoc _ basis, basis_dual, mul_one]
      _ = basis * (D * D) * dual := by
        rw [mul_assoc M M, h, ← mul_assoc M basis, h, mul_assoc basis]
  rw [blocks_conjTranspose]
  change (M * M).charpoly = _
  rw [factored, Matrix.charpoly_mul_comm, ← mul_assoc, dual_basis, one_mul]
  congr 1
  dsimp [D]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  ring

private theorem roots_diagonal (values : Index → ℂ) :
    (Matrix.diagonal values).charpoly.roots = Finset.univ.val.map values := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- The frozen trace norm for these blocks reduces to the absolute eigenvalues. -/
theorem rectangularTraceNorm_blocks (a b c d : ℝ) :
    rectangularTraceNorm (blocks a b c d) = ∑ i, |blockValues a b c d i| := by
  let h := Matrix.isHermitian_mul_conjTranspose_self (blocks a b c d)
  have roots := h.roots_charpoly_eq_eigenvalues
  rw [gram_charpoly, roots_diagonal] at roots
  have mapped := congrArg (Multiset.map (fun z : ℂ => Real.sqrt z.re)) roots
  have eq := congrArg Multiset.sum mapped
  have squareRe (x : ℝ) : ((x : ℂ)^2).re = x^2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa [rectangularTraceNorm, h, Multiset.map_map, Function.comp_def, squareRe,
    Real.sqrt_sq_eq_abs] using eq.symm

end BellDiagonal
