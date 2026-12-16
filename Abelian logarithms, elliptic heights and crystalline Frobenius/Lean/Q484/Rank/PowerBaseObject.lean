import Q484.Rank.PowerBaseChange
import Q484.Geometry.BaseTopology
import Q484.Spread.Connected

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ)

/-- The same pullback group structure used by ambientBasePoint. -/
def powerBaseOverField (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    AbelianVariety K where
  variety := ambientBase A.variety K
  group := ambientBaseGrpObj
  comm := ambientBaseComm
  smooth := by
    change Smooth (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
    infer_instance
  proper := by
    change IsProper (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
    infer_instance
  connected := Q484.Spread.baseChangeConnected K A

abbrev powerBaseObject : AbelianVariety (AlgebraicClosure ℚ) :=
  powerBaseOverField A (AlgebraicClosure ℚ)

def powerBaseIso : (powerBaseObject A).variety.left ≅
    pullback A.variety.hom (fieldSpecMap ℚ (AlgebraicClosure ℚ)) := Iso.refl _

theorem powerBaseIso_snd : (powerBaseIso A).hom ≫ pullback.snd _ _ =
    (powerBaseObject A).variety.hom := Category.id_comp _

theorem powerBaseEquiv_ambient (K : Type) [NontriviallyNormedField K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (x : (powerBaseOverField A K).points) :
    powerBaseEquiv A K (powerBaseOverField A K) (Iso.refl _) (Category.id_comp _) x =
      (ambientAddEquiv A.variety K).symm x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (x.toMul.left ≫ 𝟙 _) ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K) =
    x.toMul.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K)
  rw [Category.comp_id]

end
end Q484.Rank
