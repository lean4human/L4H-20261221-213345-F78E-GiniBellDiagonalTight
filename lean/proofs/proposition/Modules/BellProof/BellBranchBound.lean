import Target
import Mathlib

namespace BellDiagonal

abbrev Coefficients := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def invRoot : ℂ := 1 / (Real.sqrt 2 : ℂ)

private theorem invRoot_square : invRoot^2 = 1 / 2 := by
  have realSq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have complexSq : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast realSq
  unfold invRoot
  rw [div_pow, complexSq]
  norm_num

theorem normSq_invRoot : Complex.normSq invRoot = 1 / 2 := by
  rw [Complex.normSq_eq_norm_sq, ← norm_pow, invRoot_square]
  norm_num

/-- Coordinates of a coefficient matrix in the normalized Bell basis. -/
noncomputable def bellCoordinate (C : Coefficients) (k : Fin 4) : ℂ :=
  invRoot *
    if k = 0 then C 0 0 + C 1 1
    else if k = 1 then C 0 0 - C 1 1
    else if k = 2 then C 0 1 + C 1 0
    else C 0 1 - C 1 0

theorem coordinate_mass_eq (C : Coefficients) :
    (∑ k, Complex.normSq (bellCoordinate C k)) = ∑ i, ∑ j, Complex.normSq (C i j) := by
  have pair (a b : ℂ) :
      Complex.normSq (a + b) + Complex.normSq (a - b) =
        2 * (Complex.normSq a + Complex.normSq b) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [Fin.sum_univ_four]
  norm_num [bellCoordinate, Complex.normSq_mul, normSq_invRoot]
  have ends := pair (C 0 0) (C 1 1)
  have middle := pair (C 0 1) (C 1 0)
  linarith

theorem determinant_coordinates (C : Coefficients) :
    bellCoordinate C 0 ^ 2 - bellCoordinate C 1 ^ 2 -
      bellCoordinate C 2 ^ 2 + bellCoordinate C 3 ^ 2 = 2 * C.det := by
  norm_num [bellCoordinate, mul_pow, invRoot_square, Matrix.det_fin_two]
  ring

private theorem norm_four_ge (a b c d : ℂ) :
    ‖a‖ - (‖b‖ + ‖c‖ + ‖d‖) ≤ ‖a + b + c + d‖ := by
  have bound := norm_add_le (a + b + c + d) (-(b + c + d))
  rw [show a + b + c + d + -(b + c + d) = a by ring, norm_neg] at bound
  linarith [norm_add_le (b + c) d, norm_add_le b c]

theorem pureConcurrence_ge_coordinate (C : Coefficients) (normalized : normalizedBranch C)
    (k : Fin 4) : 2 * Complex.normSq (bellCoordinate C k) - 1 ≤ 2 * ‖C.det‖ := by
  let a := bellCoordinate C 0 ^ 2
  let b := -(bellCoordinate C 1 ^ 2)
  let c := -(bellCoordinate C 2 ^ 2)
  let d := bellCoordinate C 3 ^ 2
  have cost : ‖a + b + c + d‖ = 2 * ‖C.det‖ := by
    rw [show a + b + c + d = 2 * C.det by
      simpa [a, b, c, d, sub_eq_add_neg] using determinant_coordinates C,
      norm_mul]
    norm_num
  have mass : (∑ k, Complex.normSq (bellCoordinate C k)) = 1 :=
    (coordinate_mass_eq C).trans normalized
  rw [Fin.sum_univ_four] at mass
  have aa : ‖a‖ = Complex.normSq (bellCoordinate C 0) := by
    simp [a, norm_pow, Complex.normSq_eq_norm_sq]
  have bb : ‖b‖ = Complex.normSq (bellCoordinate C 1) := by
    simp [b, norm_pow, Complex.normSq_eq_norm_sq]
  have cc : ‖c‖ = Complex.normSq (bellCoordinate C 2) := by
    simp [c, norm_pow, Complex.normSq_eq_norm_sq]
  have dd : ‖d‖ = Complex.normSq (bellCoordinate C 3) := by
    simp [d, norm_pow, Complex.normSq_eq_norm_sq]
  fin_cases k
  · change 2 * Complex.normSq (bellCoordinate C 0) - 1 ≤ _
    have h := norm_four_ge a b c d
    linarith
  · change 2 * Complex.normSq (bellCoordinate C 1) - 1 ≤ _
    have h := norm_four_ge b a c d
    rw [show b + a + c + d = a + b + c + d by ring] at h
    linarith
  · change 2 * Complex.normSq (bellCoordinate C 2) - 1 ≤ _
    have h := norm_four_ge c a b d
    rw [show c + a + b + d = a + b + c + d by ring] at h
    linarith
  · change 2 * Complex.normSq (bellCoordinate C 3) - 1 ≤ _
    have h := norm_four_ge d a b c
    rw [show d + a + b + c = a + b + c + d by ring] at h
    linarith

theorem basis_coordinate (i j : Fin 4) :
    bellCoordinate (bellBranch j) i = if i = j then 1 else 0 := by
  have factor : (1 / (Real.sqrt 2 : ℂ)) = invRoot := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [bellCoordinate, bellBranch, factor] <;>
    ring_nf <;> rw [invRoot_square] <;> norm_num

theorem basis_coordinate_normSq (i j : Fin 4) :
    Complex.normSq (bellCoordinate (bellBranch j) i) = if i = j then 1 else 0 := by
  rw [basis_coordinate]
  split_ifs <;> simp

end BellDiagonal
