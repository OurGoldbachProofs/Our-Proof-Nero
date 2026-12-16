import Q484.Rank.LiePower
import Q484.Rank.TensorPower
import Q484.Rank.TangentProjections
import Q484.Rank.PowerPullComp

namespace Q484.Rank
open Q484.Geometry Q484.Spread CategoryTheory CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [Fintype I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    (T : (K ⊗[ℚ] lieSpace P.variety P.origin) ≃ₗ[K] lieSpace B.variety B.origin)

def powerLieEquiv :
    (I → K ⊗[ℚ] lieSpace A.variety A.origin) ≃ₗ[K] lieSpace B.variety B.origin :=
  (tensorPower K (liePower A P π h (fun i => tangentProjection A P (π i))
    (fun i => tangentProjection_point A P (π i)))).trans T

theorem powerLieEquiv_eval
    (hT : ∀ v a, Lie.eval B.variety B.origin (T (1 ⊗ₜ[ℚ] v))
      (localPull (X := P.variety) (Y := B.variety) (e := P.origin) (d := B.origin)
        (e.hom ≫ pullback.fst _ _) (powerBaseMap_origin P K B e he ha) a) =
      algebraMap ℚ K (Lie.eval P.variety P.origin v a))
    (v : I → lieSpace A.variety A.origin) (i : I) (a : Lie.localRing A.variety A.origin) :
    Lie.eval B.variety B.origin (powerLieEquiv A P K B π h T (fun j => 1 ⊗ₜ[ℚ] v j))
      (localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
        (powerCoordinateMap A P K B π e i) (powerCoordinateMap_zero A P K B π h e he ha i) a) =
      algebraMap ℚ K (Lie.eval A.variety A.origin (v i) a) := by
  rw [powerCoordinateMap_localPull A P K B π h e he ha i a,
    powerLieEquiv, LinearEquiv.trans_apply, tensorPower_one, hT]
  let d := fun i => tangentProjection A P (π i)
  let hd := fun i => tangentProjection_point A P (π i)
  have heq := tangentProjection_eval A P (π i) (liePower A P π h d hd v) a
  exact congrArg (algebraMap ℚ K) (heq.symm.trans
    (congrArg (fun w => Lie.eval A.variety A.origin w a)
      (liePower_proj A P π h d hd v i)))

end
end Q484.Rank
