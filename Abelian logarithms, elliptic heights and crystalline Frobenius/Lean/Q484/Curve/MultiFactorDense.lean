import Q484.Rank.FamilyGeometry
import Q484.Rank.ComplementMultiple
import Q484.Geometry.Milne

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

variable {K : Type} [Field K] [IsAlgClosed K]

set_option maxHeartbeats 1200000 in
theorem cyclicDense_of_end_separation (P : AbelianVariety K) (x : P.points)
    (ff : P.MilneFiniteFlat)
    (polar : ∀ (B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (sep : ∀ (f g : P.variety ⟶ P.variety) [IsMonHom f] [IsMonHom g] (a : ℕ), 0 < a →
      (a • x).toMul ≫ f = (a • x).toMul ≫ g → ∀ y : P.points, y.toMul ≫ f = y.toMul ≫ g) :
    P.cyclicDense x := by
  obtain ⟨B,i,hi,hc,hr⟩ := cyclic_component P x
  obtain ⟨a,y,ha,hy,_⟩ := component_variety_dense P B i x hr
  obtain ⟨T,φ,hφ,hfin,hsur,het⟩ := polar B i hc
  obtain ⟨g,m,hg,hm,he⟩ := complement_multiple B P T i φ
  have hmul : IsMonHom (P.multiplication m) := by
    apply isMonHom_of_additive
    intro U u v
    rw [P.multiplication_apply, P.multiplication_apply, P.multiplication_apply, smul_add]
    rfl
  let q := B.trivialExtension.pointMap P.trivialExtension i
  have hq (z : B.points) : (q z).toMul ≫ g ≫ i = (q z).toMul ≫ P.multiplication m := by
    rw [P.multiplication_apply, ← map_zsmul]
    change (z.toMul ≫ i) ≫ g ≫ i = (m • z).toMul ≫ i
    rw [Category.assoc, ← Category.assoc i g i, he, ← Category.assoc, B.multiplication_apply]
  have hall := sep (g ≫ i) (P.multiplication m) a ha (by rw [← hy]; exact hq y)
  obtain ⟨hfin',hflat⟩ := ff m.natAbs (Int.natAbs_pos.mpr hm)
  have := P.finite_flat_onto (P.multiplication m.natAbs).left
  have hs := P.multiplication_surjective m.natAbs
  have hrange (z : P.points) : m • z ∈ q.range := by
    refine ⟨Additive.ofMul (z.toMul ≫ g),?_⟩
    apply Additive.toMul.injective
    change (z.toMul ≫ g) ≫ i = _
    rw [Category.assoc, hall z, P.multiplication_apply]
  intro z
  obtain ⟨u,hu⟩ := hs z
  have hz : z ∈ q.range := by
    change m.natAbs • u = z at hu
    rw [← hu, ← natCast_zsmul, Int.natCast_natAbs]
    rcases abs_choice m with h | h
    · rw [h]; exact hrange u
    · rw [h, neg_smul]; exact q.range.neg_mem (hrange u)
  change z ∈ (B.trivialExtension.pointMap P.trivialExtension i).range at hz
  rw [hr] at hz
  obtain ⟨w,_,hw⟩ := hz
  rw [← hw]
  exact w.property

end
end Q484.Curve
