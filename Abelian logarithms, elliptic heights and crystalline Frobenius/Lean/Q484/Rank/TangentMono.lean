import Q484.Spread.ChartProjection
import Q484.Spread.ChartDual
import Q484.Geometry.Trivial
import Q484.Geometry.PullChart
import Q484.Geometry.CoordinateMatrix

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Q484.Local
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] (B A : AbelianVariety K)
    (f : B.variety ⟶ A.variety) [IsMonHom f]
    {d b : ℕ} (C : B.parameters (Fin d)) (hC : B.goodParameters C)
    (D : A.parameters (Fin b)) (hD : A.goodParameters D)

theorem mono_push (v : lieSpace B.variety B.origin) :
    ∃ w : lieSpace A.variety A.origin, tangentPoint w = tangentPoint v ≫ f.left ∧
      chartDerivative D w =
        chartDerivative (D.pull f (MonObj.one_comp (X := fieldSource K) f)) v := by
  have hf : B.origin.left ≫ f.left = A.origin.left :=
    congrArg (fun u : fieldSource K ⟶ A.variety => u.left)
      (show B.origin ≫ f = A.origin from MonObj.one_comp (X := fieldSource K) f)
  have h₀ : B.origin.left ≫ f.left = fieldSpecMap K K ≫ A.origin.left := by
    have hi : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      rw [Spec.map_id]
    rw [hi, Category.id_comp, hf]
  obtain ⟨w, hw⟩ := tangentPoint_exists (A := A.variety) (e := A.origin)
    (tangentPoint v ≫ f.left) (by rw [← Category.assoc, tangentPoint_zero, hf])
    (by rw [Category.assoc, Over.w f]; exact tangentPoint_base v)
  refine ⟨w, hw, ?_⟩
  have hp := hw.trans (tangentPoint_proj (X := A.variety) (Y := B.variety)
    (e := A.origin) (d := B.origin) f.left h₀ v)
  have he := Spec.map_injective
    ((cancel_mono (A.variety.left.fromSpecStalk (pointSupport A.variety A.origin))).mp hp)
  funext i
  have hi : Lie.eval A.variety A.origin w (D.germ i) =
      Lie.eval B.variety B.origin v (localPull (X := A.variety) (Y := B.variety)
        (e := A.origin) (d := B.origin) f.left h₀ (D.germ i)) :=
    congrArg (fun g : Lie.localRing A.variety A.origin ⟶ CommRingCat.of (DualNumber K) =>
      (g (D.germ i)).snd) he
  rw [localPull_germ D f.left h₀ i] at hi
  exact hi

include hD in
theorem tangentMono_injective [Mono f.left] :
    Function.Injective (chartDerivative (D.pull f (MonObj.one_comp (X := fieldSource K) f))) := by
  intro v w hvw
  obtain ⟨v', hv, hv'⟩ := mono_push B A f D v
  obtain ⟨w', hw, hw'⟩ := mono_push B A f D w
  have he : v' = w' := hD.2.1 (hv'.trans (hvw.trans hw'.symm))
  apply tangentPoint_injective
  apply (cancel_mono f.left).mp
  rw [← hv, ← hw, he]

include hD in
theorem tangentMono_rank [Mono f.left] :
    (B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hC)
      (D.pull f (MonObj.one_comp (X := fieldSource K) f))).rank = d := by
  let e := LinearEquiv.ofBijective (chartDerivative C) hC.2
  let T := (chartDerivative (D.pull f (MonObj.one_comp (X := fieldSource K) f))).comp
    e.symm.toLinearMap
  have hi : Function.Injective T :=
    (tangentMono_injective B A f D hD).comp e.symm.injective
  have he : B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hC)
      (D.pull f (MonObj.one_comp (X := fieldSource K) f)) = LinearMap.toMatrix' T := by
    ext i j
    have hj : B.trivialExtension.coordinateVector C (B.trivial_goodParameters C hC) j =
        e.symm (Pi.single j 1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact B.trivialExtension.coordinateVector_spec C (B.trivial_goodParameters C hC) j
    unfold VectorExtension.coordinateMatrix
    rw [hj]
    rfl
  rw [he]
  have hm : Function.Injective (LinearMap.toMatrix' T).mulVec := by
    intro x y hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact hi hxy
  change Module.finrank K (LinearMap.range (LinearMap.toMatrix' T).mulVecLin) = d
  rw [LinearMap.finrank_range_of_inj hm]
  simp

end
end Q484.Rank
