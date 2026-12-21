import BellProof.BellNormScalars

namespace BellDiagonal

private theorem two_complex_with_sum {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htlo : |a - b| ≤ t) (hthi : t ≤ a + b) :
    ∃ u v : ℂ, ‖u‖ = a ∧ ‖v‖ = b ∧ u + v = (t : ℂ) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans htlo
  rcases ht.eq_or_lt with zero | positive
  · have ab : a = b := by
      have zeroAbs := abs_eq_zero.mp (le_antisymm (htlo.trans (le_of_eq zero.symm)) (abs_nonneg _))
      linarith
    refine ⟨a,-(a : ℂ),?_,?_,?_⟩
    · simp [Real.norm_of_nonneg ha]
    · simpa [Real.norm_of_nonneg ha] using ab
    · simp [← zero]
  let x := (t^2 + a^2 - b^2) / (2*t)
  have eqx : 2*t*x = t^2 + a^2 - b^2 := by
    dsimp [x]
    field_simp
  have corners := abs_le.mp htlo
  have up : x ≤ a := by
    have sq : (t - a)^2 ≤ b^2 := by
      apply pow_le_pow_left₀ (abs_nonneg (t-a)) _ 2 |>.trans_eq' (sq_abs _)
      exact abs_le.mpr ⟨by linarith [corners.2], by linarith⟩
    have mult : 2*t*x ≤ 2*t*a := by nlinarith
    exact le_of_mul_le_mul_left mult (by positivity)
  have down : -a ≤ x := by
    have sq : b^2 ≤ (t+a)^2 :=
      pow_le_pow_left₀ hb (by linarith [corners.1]) 2
    have mult : (2*t)*(-a) ≤ (2*t)*x := by nlinarith
    exact le_of_mul_le_mul_left mult (by positivity)
  have hy : 0 ≤ a^2 - x^2 := by
    have absx : |x| ≤ a := abs_le.mpr ⟨down,up⟩
    have sq := pow_le_pow_left₀ (abs_nonneg x) absx 2
    simpa [sq_abs, sub_nonneg] using sq
  let y := Real.sqrt (a^2 - x^2)
  let u : ℂ := ⟨x,y⟩
  let v : ℂ := ⟨t-x,-y⟩
  have ySq : y^2 = a^2 - x^2 := Real.sq_sqrt hy
  have normU : ‖u‖^2 = a^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change x*x + y*y = a^2
    nlinarith
  have normV : ‖v‖^2 = b^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change (t-x)*(t-x) + (-y)*(-y) = b^2
    nlinarith
  refine ⟨u,v, (sq_eq_sq₀ (norm_nonneg _) ha).mp normU,
    (sq_eq_sq₀ (norm_nonneg _) hb).mp normV, ?_⟩
  apply Complex.ext <;> simp [u,v]

private theorem balanced_terms (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) (small : ∀ i, p i ≤ 1 / 2) :
    ∃ q : Fin 4 → ℂ, (∀ i, ‖q i‖ = p i) ∧ (∑ i, q i) = 0 := by
  rw [Fin.sum_univ_four] at total
  let t := max |p 0 - p 1| |p 2 - p 3|
  have upper01 : t ≤ p 0 + p 1 := by
    apply max_le <;> apply abs_le.mpr <;> constructor
    · linarith [nonneg 0]
    · linarith [nonneg 1]
    · linarith [small 3]
    · linarith [small 2]
  have upper23 : t ≤ p 2 + p 3 := by
    apply max_le <;> apply abs_le.mpr <;> constructor
    · linarith [small 1]
    · linarith [small 0]
    · linarith [nonneg 2]
    · linarith [nonneg 3]
  obtain ⟨u,v,hu,hv,h⟩ := two_complex_with_sum (nonneg 0) (nonneg 1)
    (le_max_left _ _) upper01
  obtain ⟨u',v',hu',hv',h'⟩ := two_complex_with_sum (nonneg 2) (nonneg 3)
    (le_max_right _ _) upper23
  refine ⟨![u,v,-u',-v'], ?_, ?_⟩
  · intro i
    fin_cases i <;> simpa using (by first | exact hu | exact hv | exact hu' | exact hv')
  · rw [Fin.sum_univ_four]
    change u + v + (-u') + (-v') = 0
    linear_combination h - h'

/-- Choose four complex terms of prescribed lengths whose sum has the desired norm. -/
theorem terms_of_bell_probabilities (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    ∃ q : Fin 4 → ℂ, (∀ i, ‖q i‖ = p i) ∧
      ‖∑ i, q i‖ = max 0 (2 * bellMaxProbability p - 1) := by
  by_cases small : bellMaxProbability p ≤ 1 / 2
  · have allSmall (i : Fin 4) := ((maxProbability_spec p).1 i).trans small
    obtain ⟨q,mass,sum⟩ := balanced_terms p nonneg total allSmall
    exact ⟨q,mass,by simp [sum, max_eq_left (show 2 * bellMaxProbability p - 1 ≤ 0 by linarith)]⟩
  · obtain ⟨_, k, hk⟩ := maxProbability_spec p
    let q := fun i => if i = k then (p i : ℂ) else -(p i : ℂ)
    have mass (i : Fin 4) : ‖q i‖ = p i := by
      dsimp [q]
      split_ifs <;> simp [Real.norm_of_nonneg (nonneg i)]
    have atPivot : q k = (p k : ℂ) := by simp [q]
    have rest : ∑ i ∈ Finset.univ.erase k, q i = -(∑ i ∈ Finset.univ.erase k, (p i : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [q, (Finset.mem_erase.mp hi).1]
    have castTotal : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast total
    have normSum : (∑ i, q i) = ((2 * bellMaxProbability p - 1 : ℝ) : ℂ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), rest, atPivot]
      have sum := Finset.sum_erase_add Finset.univ (fun i => (p i : ℂ)) (Finset.mem_univ k)
      rw [castTotal] at sum
      push_cast
      rw [← hk]
      linear_combination -sum
    have large : 0 ≤ 2 * bellMaxProbability p - 1 := by linarith
    exact ⟨q,mass,by rw [normSum, Complex.norm_real, Real.norm_of_nonneg large, max_eq_right large]⟩

end BellDiagonal
