import Q484.HeightFull.ModelMultiply
import Q484.HeightFull.SchemeFrames
import Q484.HeightFull.GoodFibre
import Q484.HeightFull.DVRFibre

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 2400000 in
theorem GoodFibre.of_models (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (l : ℕ) (hl : l.Prime)
    (v : Ideal (𝓞 K)) [v.IsMaximal] (hv : v.LiesOver (Ideal.span {(l : ℤ)}))
    (H : IntermediateField K Ω) {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)]
    [Algebra O H] [IsFractionRing O H]
    (base : 𝓞 K →+* O) (compat : ∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H x)
    (he : Ideal.map base v = maximalIdeal O)
    (X Y Z : Over (Spec (.of O))) [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    (π : X ⟶ Z) (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι)
    (torusO : (J → Additive Oˣ) →+ integralPoints X)
    (projO : integralPoints X →+ (I → integralPoints Y))
    (product : (I → integralPoints Y) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ Z))
    (project : ∀ d, d.toMul ≫ π = product (projO d))
    (inj : Function.Injective torusO)
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : integralPoints X →+ fieldRows G H) (k : integralPoints Y →+ fieldRows B H)
    (hk : Function.Injective k)
    (comm : ∀ y a, p (towerPoints K H Ω G (j y)) a = towerPoints K H Ω B (k (projO y a)))
    (toric : ∀ z, towerPoints K H Ω G (j (torusO z)) = i (fun s =>
      Additive.ofMul (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z s).toMul)))
    (r : integralPoints X) (integral : restrictPoints G (fieldPointArrow K Ω) R =
      towerPoints K H Ω G (j r))
    [IsFinite (modelMultiply Y N).left] [Etale (modelMultiply Y N).left]
    (generic : fieldRows B Ω ≃+ schemePoints Y (Over.mk
      (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))))
    (extension : ∀ u, generic (towerPoints K H Ω B (k u)) =
      restrictPoints Y (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) u) :
    GoodFibre G B N R i p l v := by
  obtain ⟨char,place,uniformizer⟩ := dvr_fibre_arithmetic hl v hv base he
  refine .mk H base compat place uniformizer torusO projO ?_ exactO j k hk comm toric r integral ?_
  · exact scheme_torus_frames (𝟙 _) π sections torusO projO Additive.toMul product project inj exactO
  · exact model_etale_fibres Y _ N _ generic extension

end Q484.Height
