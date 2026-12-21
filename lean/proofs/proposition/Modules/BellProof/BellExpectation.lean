import BellProof.BellBranchBound

namespace BellDiagonal

abbrev DensityIndex := Fin 2 × Fin 2
abbrev Density := Matrix DensityIndex DensityIndex ℂ

noncomputable def pairReadout (ρ : Density) (u v : DensityIndex) (s : ℝ) : ℝ :=
  ((ρ u u).re + (ρ v v).re + s * (ρ u v).re + s * (ρ v u).re) / 2

noncomputable def readout (ρ : Density) (k : Fin 4) : ℝ :=
  if k = 0 then pairReadout ρ (0,0) (1,1) 1
  else if k = 1 then pairReadout ρ (0,0) (1,1) (-1)
  else if k = 2 then pairReadout ρ (0,1) (1,0) 1
  else pairReadout ρ (0,1) (1,0) (-1)

private theorem pairReadout_branch (C : Coefficients) (u v : DensityIndex) (s : ℝ)
    (unitSign : s = 1 ∨ s = -1) :
    pairReadout (branchDensity C) u v s =
      Complex.normSq (C u.1 u.2 + (s : ℂ) * C v.1 v.2) / 2 := by
  rcases unitSign with rfl | rfl <;>
    simp [pairReadout, branchDensity, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply] <;> ring

theorem readout_branch (C : Coefficients) (k : Fin 4) :
    readout (branchDensity C) k = Complex.normSq (bellCoordinate C k) := by
  have plus (u v : DensityIndex) := pairReadout_branch C u v 1 (Or.inl rfl)
  have minus (u v : DensityIndex) := pairReadout_branch C u v (-1) (Or.inr rfl)
  fin_cases k <;>
    norm_num [readout, bellCoordinate, Complex.normSq_mul,
      normSq_invRoot, plus, minus, sub_eq_add_neg] <;> ring

theorem readout_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (ρ : ι → Density) (k : Fin 4) :
    readout (fun a b => ∑ i, (w i : ℂ) * ρ i a b) k = ∑ i, w i * readout (ρ i) k := by
  have combine (u v : DensityIndex) (s : ℝ) :
      pairReadout (fun a b => ∑ i, (w i : ℂ) * ρ i a b) u v s =
        ∑ i, w i * pairReadout (ρ i) u v s := by
    unfold pairReadout
    rw [Finset.sum_congr rfl (fun i _ => mul_div_assoc (w i) _ _ |>.symm)]
    rw [← Finset.sum_div]
    simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  unfold readout
  split_ifs <;> exact combine _ _ _

theorem readout_bellDiagonal (p : Fin 4 → ℝ) (k : Fin 4) :
    readout (bellDiagonalState p) k = p k := by
  unfold bellDiagonalState
  rw [readout_sum]
  simp_rw [readout_branch, basis_coordinate_normSq]
  simp

theorem ensemble_coordinate_mass {n : ℕ} (p : Fin 4 → ℝ) (w : Fin n → ℝ)
    (C : Fin n → Coefficients)
    (mixes : ∀ a b, (∑ i, (w i : ℂ) * branchDensity (C i) a b) = bellDiagonalState p a b)
    (k : Fin 4) :
    (∑ i, w i * Complex.normSq (bellCoordinate (C i) k)) = p k := by
  simp_rw [← readout_branch]
  rw [← readout_sum, show (fun a b => ∑ i, (w i : ℂ) * branchDensity (C i) a b) =
    bellDiagonalState p from funext (fun a => funext (mixes a)), readout_bellDiagonal]

end BellDiagonal
