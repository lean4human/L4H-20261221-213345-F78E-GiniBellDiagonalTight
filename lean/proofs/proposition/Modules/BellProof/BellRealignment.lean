import BellProof.BellNormScalars

namespace BellDiagonal

noncomputable def realignment_abs_sum (p : Fin 4 → ℝ) : ℝ :=
  (1 + |p 0 + p 1 - p 2 - p 3| + |p 0 - p 1 + p 2 - p 3| +
    |p 0 - p 1 - p 2 + p 3|) / 2

def minProbability (p : Fin 4 → ℝ) : ℝ :=
  min (min (p 0) (p 1)) (min (p 2) (p 3))

private theorem minProbability_spec (p : Fin 4 → ℝ) :
    (∀ i, minProbability p ≤ p i) ∧ ∃ i, p i = minProbability p := by
  constructor
  · intro i
    unfold minProbability
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · unfold minProbability
    rcases min_choice (min (p 0) (p 1)) (min (p 2) (p 3)) with eq | eq
    · rw [eq]
      rcases min_choice (p 0) (p 1) with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
    · rw [eq]
      rcases min_choice (p 2) (p 3) with h | h
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩

/-- The sum of the absolute values of the proposed four realignment eigenvalues. -/
theorem realignment_abs_sum_eq_max (p : Fin 4 → ℝ) (total : (∑ i, p i) = 1) :
    realignment_abs_sum p = max (2 * bellMaxProbability p) (1 - 2 * minProbability p) := by
  rw [Fin.sum_univ_four] at total
  obtain ⟨hpmax,i,imax⟩ := maxProbability_spec p
  obtain ⟨hpmin,j,jmin⟩ := minProbability_spec p
  let a := p 0 + p 1 - p 2 - p 3
  let b := p 0 - p 1 + p 2 - p 3
  let c := p 0 - p 1 - p 2 + p 3
  let result := (1 + |a| + |b| + |c|) / 2
  have positive (k : Fin 4) : 2 * p k ≤ result := by
    have aPos := le_abs_self a
    have bPos := le_abs_self b
    have cPos := le_abs_self c
    have aNeg := neg_le_abs a
    have bNeg := neg_le_abs b
    have cNeg := neg_le_abs c
    dsimp [result]
    dsimp [a,b,c] at aPos bPos cPos aNeg bNeg cNeg ⊢
    fin_cases k
    · change 2 * p 0 ≤ _
      linarith
    · change 2 * p 1 ≤ _
      linarith
    · change 2 * p 2 ≤ _
      linarith
    · change 2 * p 3 ≤ _
      linarith
  have negative (k : Fin 4) : 1 - 2 * p k ≤ result := by
    have aPos := le_abs_self a
    have bPos := le_abs_self b
    have cPos := le_abs_self c
    have aNeg := neg_le_abs a
    have bNeg := neg_le_abs b
    have cNeg := neg_le_abs c
    dsimp [result]
    dsimp [a,b,c] at aPos bPos cPos aNeg bNeg cNeg ⊢
    fin_cases k
    · change 1 - 2 * p 0 ≤ _
      linarith
    · change 1 - 2 * p 1 ≤ _
      linarith
    · change 1 - 2 * p 2 ≤ _
      linarith
    · change 1 - 2 * p 3 ≤ _
      linarith
  change result = _
  apply le_antisymm _ (max_le (imax ▸ positive i) (jmin ▸ negative j))
  have high (k : Fin 4) :
      2 * p k ≤ max (2 * bellMaxProbability p) (1 - 2 * minProbability p) :=
    (mul_le_mul_of_nonneg_left (hpmax k) (by norm_num)).trans (le_max_left _ _)
  have low (k : Fin 4) :
      1 - 2 * p k ≤ max (2 * bellMaxProbability p) (1 - 2 * minProbability p) :=
    (by linarith [hpmin k] : 1 - 2 * p k ≤ 1 - 2 * minProbability p).trans (le_max_right _ _)
  dsimp [result]
  rw [show |a| = max a (-a) from abs_eq_max_neg,
    show |b| = max b (-b) from abs_eq_max_neg,
    show |c| = max c (-c) from abs_eq_max_neg,
    max_def a (-a), max_def b (-b), max_def c (-c)]
  split_ifs <;> dsimp [a,b,c] at * <;>
    linarith [high 0,high 1,high 2,high 3,low 0,low 1,low 2,low 3]

/-- The two regimes of the scalar realignment computation. -/
theorem realignment_abs_sum_regimes (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    (1 / 2 < bellMaxProbability p → realignment_abs_sum p = 2 * bellMaxProbability p) ∧
    (bellMaxProbability p ≤ 1 / 2 → realignment_abs_sum p ≤ 1) := by
  rw [realignment_abs_sum_eq_max p total]
  obtain ⟨_,j,hj⟩ := minProbability_spec p
  have nonnegMin : 0 ≤ minProbability p := hj ▸ nonneg j
  constructor
  · intro h
    exact max_eq_left (by linarith)
  · intro h
    exact max_le (by linarith) (by linarith)

end BellDiagonal
