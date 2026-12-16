import Q484.Curve.CurveOpenDimension
import Q484.Main.EvalNonzero

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Cardinal
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem stollArcSpecializes {R : Type} [CommRing R] [IsDomain R]
    (z : PrimeSpectrum R) : (⊥ : PrimeSpectrum R) ⤳ z := by
  rw [specializes_iff_mem_closure,PrimeSpectrum.closure_singleton]
  change (⊥ : Ideal R) ≤ z.asIdeal
  exact bot_le

theorem stollArcGeneric {k K : Type} [Field k] [Field K] [Algebra k K]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
    (dim : topologicalKrullDim C.left ≤ 1) (x : Over.mk (fieldSpecMap k K) ⟶ C)
    (U : C.left.Opens) (hx : x.left (⊥ : PrimeSpectrum K) ∈ U) (t : Γ(C.left,U))
    (ht : Transcendental k (sectionValue U t x.left hx)) :
    x.left (⊥ : PrimeSpectrum K) = genericPoint C.left ∧
      ∀ V : C.left.Opens, Nonempty V → x.left (⊥ : PrimeSpectrum K) ∈ V := by
  obtain ⟨_,⟨V : C.left.Opens,hV,rfl⟩,hv,sub⟩ :=
    C.left.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  letI : Nonempty V := ⟨⟨_,hv⟩⟩
  letI : IsDomain Γ(C.left,V) := Function.Injective.isDomain
    (C.left.germToFunctionField V).hom (C.left.germToFunctionField_injective V)
  have tr := (trdeg_le_of_injective (IsScalarTower.toAlgHom k Γ(C.left,V)
    (FractionRing Γ(C.left,V))) (IsFractionRing.injective Γ(C.left,V) _)).trans
      (curve_open_dimension C dim V hV)
  let g := ambientEval V x hv
  have inj : Function.Injective g := by
    apply affine_transcendental_injective g tr
      (C.left.presheaf.map (homOfLE (show V ≤ U from sub)).op t)
    change Transcendental k (sectionValue V _ x.left hv)
    rw [Q484.Main.eval_restrict]
    exact ht
  have e : Spec.map (CommRingCat.ofHom g.toRingHom) (⊥ : PrimeSpectrum K) =
      (⊥ : PrimeSpectrum Γ(C.left,V)) := by
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    change g a = 0 ↔ a = 0
    exact map_eq_zero_iff g inj
  have ev : x.left (⊥ : PrimeSpectrum K) = hV.fromSpec (⊥ : PrimeSpectrum Γ(C.left,V)) := by
    rw [← e]
    exact congrArg (fun m : Spec (.of K) ⟶ C.left => m (⊥ : PrimeSpectrum K))
      (ambientEval_fromSpec V x hv hV).symm
  have cx : closure ({genericPoint C.left} : Set C.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ C.left).closure_genericPoint isClosed_univ
  have gx (z : C.left) : genericPoint C.left ⤳ z :=
    specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  have hg : genericPoint C.left ∈ V := (gx _).mem_open V.isOpen hv
  change genericPoint C.left ∈ (V : Set C.left) at hg
  rw [← hV.range_fromSpec] at hg
  obtain ⟨z,hz⟩ := hg
  have eq : x.left (⊥ : PrimeSpectrum K) = genericPoint C.left := by
    apply Inseparable.eq
    apply Specializes.antisymm
    · rw [ev,← hz]
      exact (stollArcSpecializes z).map hV.fromSpec.continuous
    · exact gx _
  refine ⟨eq,?_⟩
  rintro W ⟨⟨y,hy⟩⟩
  rw [eq]
  exact (gx y).mem_open W.isOpen hy

end Q484.Curve

