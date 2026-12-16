import Q473Plus.Surface.FramedChart
import Q473Plus.Cad.ExpTangent

namespace Q473Plus.Surface
open NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem pair_curve_deriv {f : ℚ_[p] → SurfaceEnd p} {N : SurfaceEnd p}
    (h : HasDerivAt f N 0) (e : f 0 = 1) (X Y : Fin 4 → ℚ_[p]) :
    HasDerivAt (fun t => standardPair (f t X) (f t Y))
      (standardPair (N X) Y + standardPair X (N Y)) 0 := by
  have coord (U : Fin 4 → ℚ_[p]) (i : Fin 4) :
      HasDerivAt (fun t => f t U i) (N U i) 0 := by
    let L : SurfaceEnd p →L[ℚ_[p]] ℚ_[p] :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℚ_[p] (Fin 4 → ℚ_[p]) U)
    exact L.hasFDerivAt.comp_hasDerivAt 0 h
  have d := (((coord X 0).mul (coord Y 2)).add ((coord X 1).mul (coord Y 3))).sub
    (((coord Y 0).mul (coord X 2)).add ((coord Y 1).mul (coord X 3)))
  simp only [e,ContinuousLinearMap.one_apply] at d
  unfold standardPair
  convert d using 1
  ring

theorem pair_curve_lie {f : ℚ_[p] → SurfaceEnd p} {N : SurfaceEnd p}
    (h : HasDerivAt f N 0) (e : f 0 = 1)
    (X Y A B : Fin 4 → ℚ_[p])
    (sim : ∀ᶠ t in 𝓝 (0 : ℚ_[p]), standardPair (f t X) (f t Y) =
      standardPair (f t A) (f t B) * standardPair X Y) :
    standardPair (N X) Y + standardPair X (N Y) =
      (standardPair (N A) B + standardPair A (N B)) * standardPair X Y := by
  exact (pair_curve_deriv h e X Y).unique
    (((pair_curve_deriv h e A B).mul_const (standardPair X Y)).congr_of_eventuallyEq sim)

end Q473Plus.Surface
