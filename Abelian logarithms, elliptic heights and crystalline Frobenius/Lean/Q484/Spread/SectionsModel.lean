import Q484.Spread.SectionsRecover
import Q484.Spread.Intermediate
import Q484.Spread.Group

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread.Model
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} {ρ : Type} [Fintype ρ]

private theorem transportChart {Z : Over (Spec (.of F))} {x : fieldSource F ⟶ X}
    {z : fieldSource F ⟶ Z} {y : fieldSource K ⟶ Y}
    (C : RegularChart X x ρ) (p : Y.left ⟶ X.left)
    (hp : y.left ≫ p = fieldSpecMap F K ≫ x.left)
    (q : Y.left ⟶ Z.left) (hq : y.left ≫ q = fieldSpecMap F K ≫ z.left)
    (r : Z.left ⟶ X.left) (hr : q ≫ r = p) :
    ∃ B : RegularChart Z z ρ, pullChart B q hq = pullChart C p hp := by
  subst p
  have hz : pointSupport Z z ∈ r ⁻¹ᵁ C.U := by
    rw [← support_pull q z y hq]
    exact (pullChart C (q ≫ r) hp).he
  exact ⟨⟨r ⁻¹ᵁ C.U, hz, fun a => r.app C.U (C.coord a)⟩, rfl⟩

theorem exactChart [Algebra.IsAlgebraic F K] [QuasiSeparatedSpace X.left]
    [TopologicalSpace.NoetherianSpace Y.left] (M : Model X Y)
    (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (hxy : y.left ≫ M.proj = fieldSpecMap F K ≫ x.left)
    (C : RegularChart Y y ρ) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ R : Model (baseChange E X) Y, R.proj ≫ (baseChangeModel E X).proj = M.proj ∧
        ∃ (B : RegularChart (baseChange E X)
            ((baseChangeModel E X).up (fieldPointArrow F E ≫ x)) ρ)
          (h₀ : y.left ≫ R.proj = fieldSpecMap E K ≫
            ((baseChangeModel E X).up (fieldPointArrow F E ≫ x)).left),
          pullChart B R.proj h₀ = C := by
  let e := M.iso ≪≫ pullbackSymmetry _ _
  have he : e.hom ≫ pullback.fst _ _ = Y.hom := by
    rw [show e.hom = M.iso.hom ≫ (pullbackSymmetry _ _).hom from rfl,
      Category.assoc, pullbackSymmetry_hom_comp_fst, M.structural]
  have hs : e.hom ≫ pullback.snd _ _ = M.proj := by
    unfold e
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd]
  obtain ⟨E, hE, B, hb, hB⟩ := Tower.exactChart e he x y (by rw [hs, hxy]) C
  let N := baseChangeModel E X
  obtain ⟨R, hR⟩ := M.factor E N
  let z := N.up (fieldPointArrow F E ≫ x)
  have ht : fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K := by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  have hz : y.left ≫ R.proj = fieldSpecMap E K ≫ z.left := by
    apply N.cartesian.hom_ext
    · have hz' : z.left ≫ N.proj = fieldSpecMap F E ≫ x.left := N.up_proj _
      rw [Category.assoc, hR, hxy, Category.assoc, hz', ← Category.assoc, ht]
    · rw [Category.assoc, R.comm, ← Category.assoc, Over.w, Category.assoc, Over.w]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  let r := N.iso.hom ≫ (pullbackSymmetry X.hom (fieldSpecMap F E)).hom
  have hr : R.proj ≫ r = e.hom ≫ Tower.projection F K X.hom E := by
    apply pullback.hom_ext
    · simp only [r, Tower.projection, baseProjection, Category.assoc,
        pullbackSymmetry_hom_comp_fst, N.structural, pullback.lift_fst]
      rw [← Category.assoc e.hom, he]
      exact (Category.assoc R.iso.hom (pullback.fst (baseChange E X).hom (fieldSpecMap E K))
        (baseChange E X).hom).symm.trans R.comm
    · simp only [r, Tower.projection, baseProjection, Category.assoc,
        pullbackSymmetry_hom_comp_snd, pullback.lift_snd, hs]
      exact hR
  obtain ⟨B', hB'⟩ := transportChart B _ hb R.proj hz r hr
  exact ⟨E, hE, R, hR, B', hz, hB'.trans hB⟩

end Q484.Spread.Model
