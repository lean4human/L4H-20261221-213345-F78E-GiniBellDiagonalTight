import BellProof.BellBranchBound
import BellProof.BellPhases

namespace BellDiagonal

private def phaseSign (k : Fin 4) (z : ℂ) : ℂ :=
  if k = 1 ∨ k = 2 then -z else z

private theorem phases (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    ∃ u : Fin 4 → ℂ, (∀ k, Complex.normSq (u k) = p k) ∧
      ‖u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 + u 3 ^ 2‖ =
        max 0 (2 * bellMaxProbability p - 1) := by
  obtain ⟨q, lengths, cost⟩ := terms_of_bell_probabilities p nonneg total
  have hasRoot (k : Fin 4) : ∃ u : ℂ, u^2 = phaseSign k (q k) :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)
  choose u hu using hasRoot
  refine ⟨u, fun k => ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, ← norm_pow, hu, phaseSign]
    split_ifs <;> simpa using lengths k
  · rw [hu 0, hu 1, hu 2, hu 3]
    rw [Fin.sum_univ_four] at cost
    convert cost using 2
    norm_num [phaseSign]

private def hadamard (i j : Fin 4) : ℂ :=
  if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

private theorem hadamard_star (i j : Fin 4) : star (hadamard i j) = hadamard i j := by
  unfold hadamard
  split_ifs <;> simp

private theorem hadamard_sq (i j : Fin 4) : (hadamard i j)^2 = 1 := by
  unfold hadamard
  split_ifs <;> norm_num

private theorem hadamard_normSq (i j : Fin 4) :
    Complex.normSq (hadamard i j) = 1 := by
  unfold hadamard
  split_ifs <;> simp

private theorem average_hadamard (f g : Fin 4 → ℂ) :
    (∑ i, (1 / 4 : ℂ) * (∑ j, hadamard i j * f j) * (∑ j, hadamard i j * g j)) =
      ∑ j, f j * g j := by
  norm_num [Fin.sum_univ_four, hadamard]
  ring

noncomputable def synthesize (u : Fin 4 → ℂ) : Coefficients :=
  fun a b => ∑ j, u j * bellBranch j a b

private theorem synthesize_coordinate (u : Fin 4 → ℂ) (k : Fin 4) :
    bellCoordinate (synthesize u) k = u k := by
  have distribute (f : Coefficients → ℂ) (h : ∀ A B : Coefficients, ∀ c d : ℂ,
      f (fun a b => c * A a b + d * B a b) = c * f A + d * f B) :
      f (synthesize u) = ∑ j, u j * f (bellBranch j) := by
    have scale (v : Coefficients) (c : ℂ) : f (fun a b => c * v a b) = c * f v := by
      simpa using h v v c 0
    have add (v w : Coefficients) : f (fun a b => v a b + w a b) = f v + f w := by
      simpa using h v w 1 1
    have expanded : synthesize u =
        (fun a b => u 0 * bellBranch 0 a b + u 1 * bellBranch 1 a b +
          u 2 * bellBranch 2 a b + u 3 * bellBranch 3 a b) := by
      funext a b
      exact Fin.sum_univ_four _
    let v : Fin 4 → Coefficients := fun j a b => u j * bellBranch j a b
    let v01 : Coefficients := fun a b => v 0 a b + v 1 a b
    let v012 : Coefficients := fun a b => v01 a b + v 2 a b
    have expression : f (synthesize u) = f (fun a b => v012 a b + v 3 a b) :=
      congrArg f expanded
    rw [expression, Fin.sum_univ_four, add v012 (v 3)]
    have value012 := add v01 (v 2)
    change f v012 = _ at value012
    have value01 := add (v 0) (v 1)
    change f v01 = _ at value01
    rw [value012, value01]
    have scaled (j : Fin 4) : f (v j) = u j * f (bellBranch j) := scale _ _
    simp only [scaled]
  rw [distribute (fun C => bellCoordinate C k)]
  · simp_rw [basis_coordinate, mul_ite, mul_one, mul_zero]
    simp
  · intro A B c d
    unfold bellCoordinate
    split_ifs <;> ring

private theorem average_density (u : Fin 4 → ℂ) (p : Fin 4 → ℝ)
    (mass : ∀ j, Complex.normSq (u j) = p j) (a b : Fin 2 × Fin 2) :
    (∑ i, ((1 / 4 : ℝ) : ℂ) *
      branchDensity (synthesize (fun j => hadamard i j * u j)) a b) =
      bellDiagonalState p a b := by
  unfold bellDiagonalState branchDensity synthesize
  have quarter : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
  simp only [quarter, star_sum, star_mul, hadamard_star, mul_assoc]
  have reorder (i j : Fin 4) :
      star (bellBranch j b.1 b.2) * (star (u j) * hadamard i j) =
        hadamard i j * (star (u j) * star (bellBranch j b.1 b.2)) := by ring
  simp_rw [reorder]
  have avg := average_hadamard (fun j => u j * bellBranch j a.1 a.2)
    (fun j => star (u j) * star (bellBranch j b.1 b.2))
  simp only [mul_assoc] at avg
  rw [avg]
  apply Finset.sum_congr rfl
  intro j _
  have proj : u j * star (u j) = (p j : ℂ) := by
    rw [← mass, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    change u j * (starRingEnd ℂ) (u j) = _
    exact Complex.mul_conj' (u j)
  rw [← proj]
  ring

/-- Four sign patterns give an ensemble with the same optimal pure concurrence. -/
theorem optimal_bell_ensemble (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    ∃ C : Fin 4 → Coefficients, (∀ i, normalizedBranch (C i)) ∧
      (∀ a b, (∑ i, ((1 / 4 : ℝ) : ℂ) * branchDensity (C i) a b) =
        bellDiagonalState p a b) ∧
      ∀ i, 2 * ‖(C i).det‖ = max 0 (2 * bellMaxProbability p - 1) := by
  obtain ⟨u,mass,cost⟩ := phases p nonneg total
  let C := fun i => synthesize (fun j => hadamard i j * u j)
  refine ⟨C, ?_, average_density u p mass, ?_⟩
  · intro i
    unfold normalizedBranch
    rw [← coordinate_mass_eq]
    simp [C, synthesize_coordinate, Complex.normSq_mul, hadamard_normSq, mass, total]
  · intro i
    have det := determinant_coordinates (C i)
    simp only [C, synthesize_coordinate, mul_pow, hadamard_sq, one_mul] at det
    rw [← cost, det, norm_mul]
    norm_num [C]

end BellDiagonal
