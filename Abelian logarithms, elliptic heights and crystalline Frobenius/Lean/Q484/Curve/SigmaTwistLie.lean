import Q484.Curve.SigmaTwist
import Q484.Curve.JacobianHigh

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
  (σ : F ≃ₐ[k] F)

local notation "T" => lieSpace A.variety A.origin

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
theorem sigmaLieInvPair {K : Type*} [Field K] (e : K ≃+* K) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
theorem sigmaLieInvPairSymm {K : Type*} [Field K] (e : K ≃+* K) :
    RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
attribute [local instance] sigmaLieInvPair sigmaLieInvPairSymm

private theorem sigmaEvalInjective : Function.Injective (Lie.eval A.variety A.origin) := by
  intro v w h
  unfold lieSpace at v w ⊢
  apply Derivation.ext
  exact fun a => congrFun h a

def sigmaLieMap (v : T) : T := (sigmaTwist_tangent A B iso σ v).choose

theorem sigmaLieMap_spec (v : T) : tangentPoint (sigmaLieMap A B iso σ v) =
    sigmaDual σ ≫ tangentPoint v ≫ modelTwist A B iso σ :=
  (sigmaTwist_tangent A B iso σ v).choose_spec

private theorem sigmaLieMap_eval :
    ∃ ψ : Lie.localRing A.variety A.origin ⟶ Lie.localRing A.variety A.origin,
      ∀ (v : T) a, Lie.eval A.variety A.origin (sigmaLieMap A B iso σ v) a =
        σ (Lie.eval A.variety A.origin v (ψ a)) := by
  let x := pointSupport A.variety A.origin
  let q := A.variety.left.fromSpecStalk x
  have hx : x = (q ≫ modelTwist A B iso σ) (IsLocalRing.closedPoint (Lie.localRing A.variety A.origin)) := by
    unfold q
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint]
    have e := congrArg (fun f : Spec (.of F) ⟶ A.variety.left => f (⊥ : PrimeSpectrum F))
      (sigmaTwist_origin A B iso σ)
    simp only [Scheme.Hom.comp_apply] at e
    have he : (galoisArrow σ).left (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum F) :=
      Subsingleton.elim (α := PrimeSpectrum F) _ _
    exact e.symm.trans (congrArg (fun t : PrimeSpectrum F =>
      modelTwist A B iso σ (A.origin.left t)) he)
  obtain ⟨ψ,hψ⟩ := stalk_factor (q ≫ modelTwist A B iso σ) x hx
  refine ⟨ψ,fun v a => ?_⟩
  have he : CommRingCat.ofHom (lieDualPoint (sigmaLieMap A B iso σ v)) =
      ψ ≫ CommRingCat.ofHom (lieDualPoint v) ≫ CommRingCat.ofHom (sigmaDualRing σ) := by
    apply Spec.map_injective
    apply (cancel_mono q).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,hψ]
    exact (sigmaLieMap_spec A B iso σ v).trans (by simp only [tangentPoint,Category.assoc,sigmaDual,q,x])
  exact congrArg (fun f : Lie.localRing A.variety A.origin ⟶ CommRingCat.of (DualNumber F) =>
    (f a).snd) he

variable [IsAlgClosed F]

theorem sigmaLieMap_inv (v : T) : sigmaLieMap A B iso σ⁻¹ (sigmaLieMap A B iso σ v) = v := by
  apply tangentPoint_injective
  rw [sigmaLieMap_spec,sigmaLieMap_spec]
  simp only [Category.assoc]
  rw [← Category.assoc,sigmaDual_inv,Category.id_comp,sigmaTwist_inv,Category.comp_id]

def sigmaLieEquiv : T ≃ₛₗ[σ.toRingEquiv.toRingHom] T where
  toFun := sigmaLieMap A B iso σ
  invFun := sigmaLieMap A B iso σ⁻¹
  left_inv := sigmaLieMap_inv A B iso σ
  right_inv := by
    intro v
    simpa only [inv_inv] using sigmaLieMap_inv A B iso σ⁻¹ v
  map_add' := by
    intro v w
    obtain ⟨ψ,hψ⟩ := sigmaLieMap_eval A B iso σ
    change sigmaLieMap A B iso σ (v+w) = sigmaLieMap A B iso σ v + sigmaLieMap A B iso σ w
    apply sigmaEvalInjective A
    funext a
    simp only [hψ,map_add,Pi.add_apply]
  map_smul' := by
    intro c v
    obtain ⟨ψ,hψ⟩ := sigmaLieMap_eval A B iso σ
    change sigmaLieMap A B iso σ (c • v) = σ c • sigmaLieMap A B iso σ v
    apply sigmaEvalInjective A
    funext a
    simp only [hψ,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

theorem sigmaLie_comm (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g]
    (h : letI := modelAction A B iso
         mapPoints A A g = conjugateAdd σ (mapPoints A A f)) (v : T) :
    sigmaLieEquiv A B iso σ (factorDifferential A A f v) =
      factorDifferential A A g (sigmaLieEquiv A B iso σ v) := by
  have ht (u : A.variety ⟶ A.variety) [IsMonHom u] (w : T) :
      tangentPoint (factorDifferential A A u w) = tangentPoint w ≫ u.left :=
    (TraceTangent.projected_exists A.variety A.variety A.origin A.origin u
      (MonObj.one_comp (X := fieldSource F) u) w).choose_spec
  apply tangentPoint_injective
  change tangentPoint (sigmaLieMap A B iso σ (factorDifferential A A f v)) =
    tangentPoint (factorDifferential A A g (sigmaLieMap A B iso σ v))
  rw [sigmaLieMap_spec,ht,ht,sigmaLieMap_spec]
  simp only [Category.assoc,sigmaTwist_comm A B iso σ f g h]

end
end Q484.Curve
