import Target
import Mathlib

namespace BellDiagonal

abbrev Index := Fin 2 × Fin 2

noncomputable def sign (k : Fin 4) (i : Index) : ℂ :=
  if k = 0 then (if i.1 = i.2 then 1 else 0)
  else if k = 1 then (if i.1 = i.2 then (if i.1 = 0 then 1 else -1) else 0)
  else if k = 2 then (if i.1 ≠ i.2 then 1 else 0)
  else (if i.1 ≠ i.2 then (if i.1 = 0 then 1 else -1) else 0)

private noncomputable def scale : ℂ := 1 / (Real.sqrt 2 : ℂ)

private theorem sign_star (k : Fin 4) (i : Index) : star (sign k i) = sign k i := by
  unfold sign
  split_ifs <;> simp

private theorem scale_square : scale * star scale = 1 / 2 := by
  have hreal : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hcomplex : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast hreal
  have nonzeroReal : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have nonzero : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr nonzeroReal
  unfold scale
  rw [show star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) by simp]
  field_simp
  linear_combination -hcomplex

private theorem branchEntry (k : Fin 4) (i j : Index) :
    branchDensity (bellBranch k) i j = (1 / 2 : ℂ) * (sign k i * sign k j) := by
  change (scale * sign k i) * star (scale * sign k j) = _
  rw [star_mul, sign_star, ← scale_square]
  ring

/-- Two symmetric 2×2 blocks in the even and odd parity coordinate pairs. -/
def blocks (a b c d : ℂ) : Matrix Index Index ℂ :=
  fun i j =>
    if i = j then (if i.1 = i.2 then a else b)
    else if i.1 ≠ j.1 ∧ i.2 ≠ j.2 then (if i.1 = i.2 then c else d)
    else 0

theorem partialTranspose_blocks (p : Fin 4 → ℝ) :
    partialTransposeA (bellDiagonalState p) =
      blocks (((p 0 : ℂ) + p 1) / 2) (((p 2 : ℂ) + p 3) / 2)
        (((p 2 : ℂ) - p 3) / 2) (((p 0 : ℂ) - p 1) / 2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [partialTransposeA, bellDiagonalState, branchEntry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [blocks, sign] <;> ring

theorem realignment_blocks (p : Fin 4 → ℝ) :
    realignment (bellDiagonalState p) =
      blocks (((p 0 : ℂ) + p 1) / 2) (((p 0 : ℂ) - p 1) / 2)
        (((p 2 : ℂ) + p 3) / 2) (((p 2 : ℂ) - p 3) / 2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [realignment, bellDiagonalState, branchEntry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [blocks, sign] <;> ring

end BellDiagonal
