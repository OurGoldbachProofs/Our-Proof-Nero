import Q484.HeightFull.LabelPool
import Q484.Height.ComplexTorsion

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry Q484.Readout
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K L] [Algebra K M]
  [Algebra M L] [IsScalarTower K M L] [Normal K M] [DecidableEq L]
  (W : WeierstrassCurve.Affine K)
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  {N p : ℕ} [NeZero N]

theorem label_kernel (h : p ∣ N)
    (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (g : M ≃ₐ[K] M)
    (fixed : ∀ z : killedBy p (schemePoints B (Over.mk (fieldSpecMap K M))), g • z.val = z.val)
    (gaux : L ≃ₐ[K] L) (restrict : gaux.restrictNormal M = g) :
    gaux ∈ weierstrassKernel W L p := by
  letI := weierstrassAction W L
  let j := b.toAddMonoidHom.comp (towerPoints K M L B)
  have hj : Function.Injective j := b.injective.comp (towerPoints_injective K M L B)
  have hs := (complexTorsion_bijective N (NeZero.ne N) j hj
      (complexTorsion_card_of_basis N β (NeZero.ne N)) ha).2
  intro z
  obtain ⟨w,hw⟩ := hs ⟨z.val,by
    change N • z.val = 0
    rw [← Nat.div_mul_cancel h,mul_smul,show p • z.val = 0 from z.property,smul_zero]⟩
  have hz : j w.val = z.val := congrArg Subtype.val hw
  have hp : p • w.val = 0 := by
    apply hj
    rw [map_nsmul,hz,map_zero]
    exact z.property
  change gaux • z.val = z.val
  rw [← hz]
  change gaux • b (towerPoints K M L B w.val) = b (towerPoints K M L B w.val)
  have hwfix : g • w.val = w.val := fixed ⟨w.val,hp⟩
  rw [← hb,← towerPoints_commutes,restrict,hwfix]

end Q484.Height


