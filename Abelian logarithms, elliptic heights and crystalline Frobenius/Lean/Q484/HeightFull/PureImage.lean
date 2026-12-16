import Q484.HeightFull.PureRebase
import Q484.Height.ComplexTorsion

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine Q484.Geometry Q484.Readout

variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K L] [Algebra K M]
  [Algebra M L] [IsScalarTower K M L] [Normal K M] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} {N p : ℕ} [NeZero N] [NeZero p]

theorem pure_full_image (d : CurveBetti W L)
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (h : p ∣ N)
    (full : ∀ A : (Mat2 (ZMod p))ˣ, ∃ g : L ≃ₐ[K] L, d.finiteMatrix p (NeZero.ne p) g = A.val)
    (A : (Mat2 (ZMod p))ˣ) :
    ∃ g : M ≃ₐ[K] M, ∀ X : PureCopies (ZMod N),
      (pureRepresentation N β g X).1.map (ZMod.castHom h (ZMod p)) =
        A.val * X.1.map (ZMod.castHom h (ZMod p)) ∧
      (pureRepresentation N β g X).2.map (ZMod.castHom h (ZMod p)) =
        A.val * X.2.map (ZMod.castHom h (ZMod p)) := by
  letI := weierstrassAction W L
  have onto : Function.Surjective (torsionProjection N (towerPoints K M L B)) := by
    have hs := (complexTorsion_bijective N (NeZero.ne N)
      (b.toAddMonoidHom.comp (towerPoints K M L B))
      (b.injective.comp (towerPoints_injective K M L B))
      (complexTorsion_card_of_basis N β (NeZero.ne N)) (d.ha N (NeZero.ne N))).2
    intro z
    obtain ⟨w,hw⟩ := hs (torsionProjection N b.toAddMonoidHom z)
    exact ⟨w,Subtype.ext (b.injective (congrArg Subtype.val hw))⟩
  obtain ⟨c,_,hc⟩ := curveTowerBasis M B N (NeZero.ne N) d onto b hb
  obtain ⟨U,hU⟩ := pureBlock_rebase (Γ := M ≃ₐ[K] M) c β
  let f : Mat2 (ZMod N) →+* Mat2 (ZMod p) := (ZMod.castHom h (ZMod p)).mapMatrix
  let V : (Mat2 (ZMod p))ˣ := ⟨f U.val,f (U⁻¹).val,
    by rw [← map_mul, Units.mul_inv, map_one],
    by rw [← map_mul, Units.inv_mul, map_one]⟩
  obtain ⟨g,hg⟩ := full (V⁻¹ * A * V)
  have hs (S : Mat2 (ZMod N)) :
      f (pureBlock N β (g.restrictNormal M) S) = A.val * f S := by
    rw [hU,hc,d.finiteAction,map_mul,map_mul,map_mul]
    have hm : f (d.finiteMatrix N (NeZero.ne N) g) = (V⁻¹ * A * V).val :=
      (d.finiteReduce (NeZero.ne p) (NeZero.ne N) h g).trans hg
    rw [hm]
    change V.val * ((V⁻¹ * A * V).val * ((V⁻¹).val * f S)) = _
    have hv : V * (V⁻¹ * A * V) * V⁻¹ = A := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (fun T : (Mat2 (ZMod p))ˣ => T.val * f S) hv
  exact ⟨g.restrictNormal M, fun X => ⟨hs X.1,hs X.2⟩⟩

end Q484.Height


