import Q484.Curve.EtaleDifferential
import Q484.Rank.BaseReduced
import Q484.Geometry.OrbitDense
import Q484.Rank.LieDimension
import Q484.Local.ClosedGroupDimension

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] (A : AbelianVariety F)

theorem positive_points_ext [IsAlgClosed F] (f g : A.variety ⟶ A.variety)
    (h : ∀ x : A.points, x.toMul ≫ f = x.toMul ≫ g) : f = g := by
  have : AlgebraicGeometry.IsReduced A.variety.left := reduced_smooth_scheme A.variety.hom
  apply Over.OverMorphism.ext
  have hd : IsDominant (equalizer.ι f.left g.left) := by
    refine ⟨(denseRange_pointSupport A.variety).mono ?_⟩
    rintro _ ⟨y,rfl⟩
    have he : y.left ≫ f.left = y.left ≫ g.left :=
      congrArg (fun z : fieldSource F ⟶ A.variety => z.left) (h (Additive.ofMul y))
    refine ⟨equalizer.lift y.left he (⊥ : PrimeSpectrum F), ?_⟩
    exact congrArg (fun q : Spec (.of F) ⟶ A.variety.left =>
      q (⊥ : PrimeSpectrum F)) (equalizer.lift_ι y.left he)
  exact ext_of_isDominant_of_isSeparated A.variety.hom
    (by rw [Over.w f,Over.w g]) (equalizer.ι f.left g.left) (equalizer.condition _ _)

variable [IsAlgClosed F]

theorem positive_points (hd : 0 < Module.finrank F (lieSpace A.variety A.origin)) :
    Nontrivial A.points := by
  rcases subsingleton_or_nontrivial A.points with h | h
  · have he : 𝟙 A.variety = (1 : A.variety ⟶ A.variety) := by
      apply positive_points_ext A
      intro x
      exact Additive.ofMul.injective (Subsingleton.elim (α := A.points) _ _)
    have hz (v : lieSpace A.variety A.origin) : invariantTangent v = 1 := by
      calc
        _ = invariantTangent v ≫ 𝟙 A.variety := (Category.comp_id _).symm
        _ = 1 := by rw [he,MonObj.comp_one]
    have hs : Subsingleton (lieSpace A.variety A.origin) := by
      constructor
      intro u v
      exact tangentPoint_injective (congrArg (fun a : dualFieldSource F ⟶ A.variety => a.left)
        ((hz u).trans (hz v).symm))
    exact False.elim (hd.ne' Module.finrank_zero_of_subsingleton)
  · exact h

theorem positive_parameter_points {d : ℕ} (C : A.parameters (Fin d))
    (good : A.goodParameters C) (hd : 0 < d) : Nontrivial A.points := by
  apply positive_points A
  simpa only [← card_eq_lie_finrank A C good, Fintype.card_fin] using hd

theorem positive_krull_points (hd : 0 < topologicalKrullDim A.variety.left) :
    Nontrivial A.points := by
  apply positive_points A
  have h := hd.trans_le (closedGroupDimension A.variety A.origin)
  exact_mod_cast h

end Q484.Curve

