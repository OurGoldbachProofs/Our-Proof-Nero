import Q484.Readout.TranslatedSection
import Q484.Local.DualTranslate
import Q484.Spread.ChartProjection
import Q484.TangentBase.Lift

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Readout
open Q484.Geometry Q484.Local Q484.Spread Q484.TangentBase

set_option maxHeartbeats 1800000

theorem standardTangent_projection {K : Type} [Field K]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A} {n : ℕ}
    (c : RegularChart A e (Fin n)) (good : chartGood c) (i : Fin n) :
    ∃ v : lieSpace A e, ∀ (L : Type) [Field L] [Algebra K L],
      tangentPoint ((baseCoordinates L c good).symm (Pi.single i 1)) ≫ baseProj A L =
        Spec.map (CommRingCat.ofHom (dualScalarMap K L)) ≫ tangentPoint v := by
  obtain ⟨v, hv⟩ := good.2.2 (Pi.single i 1)
  refine ⟨v, ?_⟩
  intro L _ _
  obtain ⟨w, hw⟩ := lift_dual (baseProj A L) (baseOrigin_proj L e)
    (IsPullback.of_hasPullback A.hom (fieldSpecMap K L))
    (dualScalar L v) (fun _ => rfl) (dualScalar_constants L v)
  have he : w = (baseCoordinates L c good).symm (Pi.single i 1) := by
    apply (baseCoordinates L c good).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    have hx := congrArg (fun r : Lie.localRing A e →+* DualNumber L => (r (c.germ j)).snd) hw
    change Lie.eval _ _ w (baseLocal L e (c.germ j)) =
      algebraMap K L (Lie.eval _ _ v (c.germ j)) at hx
    have hj : Lie.eval _ _ v (c.germ j) = (Pi.single i 1 : Fin n → K) j := congrFun hv j
    rw [baseChart_germ, hj] at hx
    change Lie.eval _ _ w ((baseChart L c).germ j) = _
    rw [hx]
    simp only [Pi.single_apply]
    split_ifs <;> simp

  rw [← he, tangentPoint_proj (baseProj A L) (baseOrigin_proj L e)]
  have hcomp : CommRingCat.ofHom (localPull (baseProj A L) (baseOrigin_proj L e)) ≫
      CommRingCat.ofHom (lieDualPoint w) =
      CommRingCat.ofHom (lieDualPoint v) ≫ CommRingCat.ofHom (dualScalarMap K L) :=
    CommRingCat.hom_ext hw
  rw [hcomp, Spec.map_comp, Category.assoc]
  rfl

end Q484.Readout

