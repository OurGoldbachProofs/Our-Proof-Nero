import Q484.JointCrystal.CurvePureTower
import Q484.Division.Torsion

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout
noncomputable section

variable {E C : Type*} [AddCommGroup E] [AddCommGroup C]
  (f : E →+ C) (hf : Function.Injective f) (n : ℕ)
  (desc : ∀ z p, n • z = f p → ∃ q, f q = z)

include hf desc in
theorem curveComplexTorsion : Function.Bijective (torsionProjection n f) := by
  refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
  intro z
  have hz : n • z.val = 0 := z.property
  obtain ⟨q, hq⟩ := desc z.val 0 (hz.trans (map_zero f).symm)
  refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
  change n • q = 0
  apply hf
  rw [map_nsmul, hq, hz, map_zero]

include hf desc in
theorem curveComplexDivision (hn : n ≠ 0) (exp : ℂ →+ C) (hexp : Function.Surjective exp) :
    Function.Surjective (fun p : E => n • p) := by
  intro p
  obtain ⟨v, hv⟩ := hexp (f p)
  have hz : n • exp ((n : ℚ)⁻¹ • v) = f p := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, hv]
  obtain ⟨q, hq⟩ := desc _ p hz
  refine ⟨q, hf ?_⟩
  change f (n • q) = f p
  rw [map_nsmul, hq, hz]

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [hclosed : IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
  (b : A.pointsOver L ≃+ Point (W.baseChange L))
  (c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ))

def curveComplexMap : Point (W.baseChange L) →+ Point ((W.baseChange L).baseChange ℂ) :=
  c.toAddMonoidHom.comp ((towerPoints K L ℂ A.variety).comp b.symm.toAddMonoidHom)

theorem curveComplexMap_injective : Function.Injective (curveComplexMap W A b c) :=
  c.injective.comp ((towerPoints_injective K L ℂ A.variety).comp b.symm.injective)

include hclosed in
theorem curveComplexMap_descends {m : ℕ} (hfin : IsFinite (A.multiplication m).left)
    (z : Point ((W.baseChange L).baseChange ℂ)) (p : Point (W.baseChange L))
    (hz : m • z = curveComplexMap W A b c p) :
    ∃ q, curveComplexMap W A b c q = z := by
  change m • z = c (towerPoints K L ℂ A.variety (b.symm p)) at hz
  obtain ⟨t, ht⟩ := Q484.Division.division_point_descends L A hfin (c.symm z) (b.symm p)
    (by rw [← map_nsmul, hz, c.symm_apply_apply])
  refine ⟨b t, ?_⟩
  change c (towerPoints K L ℂ A.variety (b.symm (b t))) = z
  rw [b.symm_apply_apply, ht, c.apply_symm_apply]

variable (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (hexp : Function.Surjective exp)

include hclosed b c hexp in
theorem curveComplexMap_surjective_nsmul {m : ℕ} (hm : m ≠ 0)
    (hfin : IsFinite (A.multiplication m).left) :
    Function.Surjective (fun p : Point (W.baseChange L) => m • p) :=
  curveComplexDivision _ (curveComplexMap_injective W A b c) m
    (curveComplexMap_descends W A b c hfin) hm exp hexp

def curveComplexBetti (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
    (b : A.pointsOver L ≃+ Point (W.baseChange L))
    (c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ))
    (hfin : ∀ m : ℕ, m ≠ 0 → IsFinite (A.multiplication m).left)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) : CurveBetti W L where
  exp := exp
  Λ := Λ
  hexp := hexp
  hinj := hinj
  exactness := exactness
  ha m hm := by
    have h := curveComplexTorsion _ (curveComplexMap_injective W A b c) m
      (curveComplexMap_descends W A b c (hfin m hm))
    exact (Nat.card_congr (Equiv.ofBijective _ h)).trans
      (complexTorsion_card_of_basis m (periodBasis exp Λ hexp hinj exactness m hm) hm)

end
end Q484.JointCrystal

