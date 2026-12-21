import BellProof.BellConvexLower
import BellProof.BellPureGini

namespace BellDiagonal

theorem giniConcurrence_convex : ConvexOn ℝ (Set.Icc 0 1) giniConcurrence := by
  let s := Set.Icc (0 : ℝ) 1
  let inner := fun x : ℝ => 1 - x^2
  have hs : Convex ℝ s := convex_Icc _ _
  have power : ConvexOn ℝ s (fun x : ℝ => x^2) :=
    (convexOn_pow 2).subset (fun _ hx => hx.1) hs
  have concave : ConcaveOn ℝ s inner := (concaveOn_const 1 hs).sub power
  have image_nonneg : inner '' s ⊆ Set.Ici 0 := by
    rintro y ⟨x,hx,rfl⟩
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    change 0 ≤ 1 - x^2
    nlinarith
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have xnonnegative := image_nonneg ⟨x,hx,rfl⟩
  have ynonnegative := image_nonneg ⟨y,hy,rfl⟩
  have sqrtJensen := Real.strictConcaveOn_sqrt.concaveOn.2
    xnonnegative ynonnegative ha hb hab
  have monotone := Real.sqrt_le_sqrt (concave.2 hx hy ha hb hab)
  simp only [smul_eq_mul, giniConcurrence] at sqrtJensen monotone ⊢
  change a * Real.sqrt (inner x) + b * Real.sqrt (inner y) ≤ _ at sqrtJensen
  change _ ≤ Real.sqrt (1 - (a*x+b*y)^2) at monotone
  have add := sqrtJensen.trans monotone
  dsimp [inner] at add
  nlinarith

theorem giniConcurrence_mono_nonneg : MonotoneOn giniConcurrence (Set.Ici 0) := by
  intro x hx y _ le
  unfold giniConcurrence
  have power : x^2 ≤ y^2 := pow_le_pow_left₀ hx le 2
  exact sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left power 1)) 1

theorem mixedGiniCosts_bell_nonempty (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) : (giniEnsembleCosts (bellDiagonalState p)).Nonempty :=
  ⟨∑ j, p j * pureGini (bellBranch j),
    ⟨4,p,bellBranch,nonneg,total,bellBranch_normalized,fun _ _ => rfl,rfl⟩⟩

theorem bellDiagonal_gini_le_cost (p : Fin 4 → ℝ) {cost : ℝ}
    (admitted : cost ∈ giniEnsembleCosts (bellDiagonalState p)) :
    giniConcurrence (max 0 (2 * bellMaxProbability p - 1)) ≤ cost := by
  obtain ⟨n,w,C,nonneg,total,normalized,mixes,eqCost⟩ := admitted
  let branch := fun i : Fin n => 2 * ‖(C i).det‖
  have costMem : (∑ i, w i * branch i) ∈ concurrenceCosts (bellDiagonalState p) :=
    ⟨n,w,C,nonneg,total,normalized,mixes,rfl⟩
  have lower := bellDiagonal_le_cost p costMem
  have upto : giniConcurrence (max 0 (2 * bellMaxProbability p - 1)) ≤
      giniConcurrence (∑ i, w i * branch i) :=
    giniConcurrence_mono_nonneg (Set.mem_Ici.mpr (le_max_left 0 _))
      (Set.mem_Ici.mpr (Finset.sum_nonneg (fun i _ =>
        mul_nonneg (nonneg i) (by dsimp [branch]; positivity)))) lower
  have jensen := giniConcurrence_convex.map_sum_le
    (t := (Finset.univ : Finset (Fin n))) (w := w) (p := branch)
    (fun i _ => nonneg i) total (fun i _ => branch_concurrence_mem_Icc (C i) (normalized i))
  rw [eqCost]
  simp_rw [pureGini_eq_giniConcurrence _ (normalized _)]
  exact upto.trans (by simpa only [smul_eq_mul] using jensen)

theorem bellDiagonal_gini_lower (p : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) = 1) :
    giniConcurrence (max 0 (2 * bellMaxProbability p - 1)) ≤ mixedGini (bellDiagonalState p) :=
  le_csInf (mixedGiniCosts_bell_nonempty p nonneg total) (fun _ => bellDiagonal_gini_le_cost p)

end BellDiagonal
