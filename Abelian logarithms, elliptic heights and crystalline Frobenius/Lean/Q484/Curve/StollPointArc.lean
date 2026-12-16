import Q484.Curve.SchemeParameter
import Q484.Curve.StollArcFraction
import Q484.Curve.StollEtaleParameter
import Q484.Curve.StollEtaleArc

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem stollPointArcOfCharacters {k L : Type} [Field k] [NontriviallyNormedField L]
    [Algebra k L] (C : Over (Spec (.of k))) (x : fieldSource k ⟶ C)
    (B : C.left.Opens) (hB : IsAffineOpen B) (hx : pointSupport C x ∈ B)
    (b : Γ(C.left,B)) (v : L → Γ(C.left,B) →ₐ[k] L)
    (h0 : ∀ a, v 0 a = algebraMap k L (stollResidue C x (stollArcGerm C x B hx a)))
    (analytic : ∀ a, AnalyticAt L (fun w => v w a) 0)
    (hb : (fun w => v w b) =ᶠ[𝓝 0] id) :
    ∃ (y : L → (Over.mk (fieldSpecMap k L) ⟶ C))
      (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum L) ∈ B),
      y 0 = fieldPointArrow k L ≫ x ∧
      (∀ a, AnalyticAt L (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
      (fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w := by
  choose y hy hv using fun w => curve_section_character B hB (v w)
  have heval (w : L) (a : Γ(C.left,B)) : sectionValue B a (y w).left (hy w) = v w a :=
    DFunLike.congr_fun (hv w) a
  refine ⟨y,hy,?_,?_,?_⟩
  · let z := fieldPointArrow k L ≫ x
    have hz : z.left (⊥ : PrimeSpectrum L) ∈ B := by
      change x.left (fieldSpecMap k L (⊥ : PrimeSpectrum L)) ∈ B
      rw [show fieldSpecMap k L (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum k) from
        Subsingleton.elim (α := PrimeSpectrum k) _ _]
      exact hx
    have he : v 0 = ambientEval B z hz := by
      ext a
      rw [h0]
      change algebraMap k L (Lie.augmentation C x
        (C.left.presheaf.germ B (pointSupport C x) hx a)) = _
      rw [stoll_augmentation_section]
      exact (sectionValue_fieldSpecMap (K := k) (L := L) B a x.left hz hx).symm
    apply Over.OverMorphism.ext
    rw [← ambientEval_fromSpec B (y 0) (hy 0) hB, hv, he]
    exact ambientEval_fromSpec B z hz hB
  · intro a
    simp only [heval]
    exact analytic a
  · simp only [heval]
    exact hb

theorem stollPointArc {k : Type} [Field k] [IsAlgClosed k]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra k L]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [Smooth C.hom]
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π) :
    ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
      (y : L → (Over.mk (fieldSpecMap k L) ⟶ C))
      (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum L) ∈ B),
      y 0 = fieldPointArrow k L ≫ x ∧
      (∀ a, AnalyticAt L (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
      ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        C.left.presheaf.germ B (pointSupport C x) hx b = π := by
  obtain ⟨B,hB,hx,b,hbπ,het⟩ := stollEtaleParameter C x π irr
  have hπ : stollResidue C x π = 0 := by
    have sur : Function.Surjective (stollResidue C x).toRingHom := fun a =>
      ⟨algebraMap k (stollStalk C x) a,(stollResidue C x).commutes a⟩
    letI := IsLocalHom.of_surjective (stollResidue C x).toRingHom sur
    by_contra h
    exact irr.not_isUnit (isUnit_of_map_unit (stollResidue C x).toRingHom π (isUnit_iff_ne_zero.mpr h))
  obtain ⟨v,h0,ha,hb⟩ := stollEtaleArc L ((stollResidue C x).comp (stollArcGerm C x B hx))
    b (by rw [AlgHom.comp_apply,hbπ,hπ]) het
  obtain ⟨y,hy,hy0,analytic,param⟩ := stollPointArcOfCharacters C x B hB hx b v h0 ha hb
  exact ⟨B,hB,hx,y,hy,hy0,analytic,b,param,hbπ⟩

end Q484.Curve
