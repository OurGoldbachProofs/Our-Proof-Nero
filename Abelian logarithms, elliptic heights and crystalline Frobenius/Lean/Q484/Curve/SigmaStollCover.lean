import Q484.Curve.StollLiftActual
import Q484.Curve.StollNormalized
import Q484.Curve.StollSchemeSumActual
import Q484.Curve.QuotientEvaluation
namespace Q484.Curve
open AlgebraicGeometry Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type} [Field k] (A P : AbelianVariety k)
  {I : Type} [DecidableEq I] (π : I → (P.variety ⟶ A.variety))
  [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

/-- Insert a rational factor using the identity section in all other slots. -/
noncomputable def sigmaPowerInclusion (j : I) : A.variety ⟶ P.variety :=
  Fan.IsLimit.lift h (fun i => if j = i then 𝟙 A.variety else 1)

theorem sigmaPowerInclusion_proj (j i : I) :
    sigmaPowerInclusion A P π h j ≫ π i = if j = i then 𝟙 A.variety else 1 :=
  Fan.IsLimit.fac h (fun k => if j = k then 𝟙 A.variety else 1) i

instance sigmaPowerInclusion_isMonHom (j : I) :
    IsMonHom (sigmaPowerInclusion A P π h j) := by
  have hp (i : I) : IsMonHom (sigmaPowerInclusion A P π h j ≫ π i) := by
    rw [sigmaPowerInclusion_proj]
    split
    · infer_instance
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
  constructor
  · apply Fan.IsLimit.hom_ext h
    intro i
    change (_ ≫ _) ≫ π i = _ ≫ π i
    rw [Category.assoc, IsMonHom.one_hom (π i)]
    exact IsMonHom.one_hom (sigmaPowerInclusion A P π h j ≫ π i)
  · apply Fan.IsLimit.hom_ext h
    intro i
    change (_ ≫ _) ≫ π i = (_ ≫ _) ≫ π i
    rw [Category.assoc, Category.assoc, IsMonHom.mul_hom (π i),
      tensorHom_comp_tensorHom_assoc]
    exact IsMonHom.mul_hom (sigmaPowerInclusion A P π h j ≫ π i)

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
theorem sigma_power_point {r : ℕ} (g : Fin r → A.points) (F : FamilyGeometry A g) :
    F.point = ∑ i, mapPoints A F.P (sigmaPowerInclusion A F.P F.π F.limit i) (g i) := by
  apply Additive.toMul.injective
  apply Fan.IsLimit.hom_ext F.limit
  intro j
  apply Additive.ofMul.injective
  change mapPoints F.P A (F.π j) F.point = mapPoints F.P A (F.π j) (∑ i, _)
  rw [map_sum,Finset.sum_eq_single j]
  · change Additive.ofMul (F.point.toMul ≫ F.π j) =
      Additive.ofMul (((g j).toMul ≫ sigmaPowerInclusion A F.P F.π F.limit j) ≫ F.π j)
    rw [F.proj,Category.assoc,sigmaPowerInclusion_proj,if_pos rfl,Category.comp_id]
  · intro i _ ne
    change Additive.ofMul (((g i).toMul ≫ sigmaPowerInclusion A F.P F.π F.limit i) ≫ F.π j) = _
    rw [Category.assoc,sigmaPowerInclusion_proj,if_neg ne,MonObj.comp_one]
    rfl
  · simp

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ}

theorem sigma_stoll_cover (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hL : A.normalizedLog p D L)
    (zero : ∀ (B : AbelianVariety k) (i : B.variety ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ v ∈ subgroupLie B A i D, algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) →
      subgroupPoints B A i = ⊥)
    (polar : ∀ (P B : AbelianVariety k) (i : B.variety ⟶ P.variety) [IsMonHom i] [IsClosedImmersion i.left],
      ∃ (D : AbelianVariety k) (φ : P.variety ⟶ D.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (split : ∀ (R B : AbelianVariety k) (u : R.variety ⟶ B.variety) [IsMonHom u],
      Function.Surjective (mapPoints R B u) →
      ∃ (s : B.variety ⟶ R.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧ s ≫ u = B.multiplication (t : ℤ)) :
    ∀ y ∈ logPreimage Γ L K, ∃ (r m : ℕ) (g : Fin r → A.points)
      (e : Fin r → (A.variety ⟶ A.variety)) (he : ∀ i, IsMonHom (e i)),
      letI := he
      0 < m ∧ Set.range g ⊆ Γ ∧ m • y = ∑ i, mapPoints A A (e i) (g i) := by
  intro y hy
  obtain ⟨r,g,F,x,hg',_,hx,eq,hs,_⟩ := stoll_normalized_family main D hg Γ p hd L hL
  obtain ⟨m,z,hm,hz,dense⟩ := component_variety_dense F.P F.B F.f F.point F.image
  obtain ⟨H,inc,mon,closed,rep,_,_⟩ := stoll_scheme_all_subgroups K p A D
  letI := mon
  letI := closed
  have kill : ∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) D,
      algebraMap k K ∘ v ∈ columnsAt (stollMatrix D F) x) →
      subgroupPoints (H i) A (inc i) ≤ (mapPoints A A (𝟙 _)).ker := by
    intro i hi
    rw [hs] at hi
    rw [zero _ _ hi]
    exact bot_le
  obtain ⟨f,mf,t,ht,hf⟩ := stoll_lift_actual main D hg F Γ p hd L hL x hx eq hs m z hm hz dense
    (fun R => split R F.B) H inc rep A (𝟙 _) kill y ⟨y,hy,congrArg Additive.ofMul (Category.comp_id y.toMul)⟩
  obtain ⟨Q,φ,mφ,fin,sur,et⟩ := polar F.P F.B F.f
  obtain ⟨b,w,_,hb,mw,inv,_,_⟩ := quotient_isogeny_inverse F.B Q (F.f ≫ φ)
  let u := φ ≫ w ≫ f
  have mu : IsMonHom u := by unfold u; infer_instance
  have hu : mapPoints F.P A u (mapPoints F.B F.P F.f z) = (b*t) • y := by
    rw [mul_smul,← hf,← map_nsmul]
    apply Additive.toMul.injective
    change (z.toMul ≫ F.f) ≫ φ ≫ w ≫ f = (b • z).toMul ≫ f
    rw [Category.assoc z.toMul,← Category.assoc F.f φ,← Category.assoc (F.f ≫ φ),inv,
      ← Category.assoc z.toMul,F.B.multiplication_apply,natCast_zsmul]
  let e := fun i => sigmaPowerInclusion A F.P F.π F.limit i ≫ F.P.multiplication (m : ℤ) ≫ u
  have mm : IsMonHom (F.P.multiplication (m : ℤ)) := by
    apply isMonHom_of_additive
    intro T v w
    rw [F.P.multiplication_apply,F.P.multiplication_apply,F.P.multiplication_apply,smul_add]
    rfl
  refine ⟨r,b*t,g,e,fun i => by unfold e u; infer_instance,Nat.mul_pos hb ht,hg',?_⟩
  change mapPoints F.B F.P F.f z = m • F.point at hz
  rw [← hu,hz,sigma_power_point A g F,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Additive.toMul.injective
  change (m • mapPoints A F.P (sigmaPowerInclusion A F.P F.π F.limit i) (g i)).toMul ≫ u =
    (g i).toMul ≫ sigmaPowerInclusion A F.P F.π F.limit i ≫ F.P.multiplication (m : ℤ) ≫ u
  rw [← Category.assoc (g i).toMul,← Category.assoc ((g i).toMul ≫ _)]
  let q := mapPoints A F.P (sigmaPowerInclusion A F.P F.π F.limit i) (g i)
  change (m • q).toMul ≫ u = (q.toMul ≫ F.P.multiplication (m : ℤ)) ≫ u
  rw [F.P.multiplication_apply,natCast_zsmul]

end Q484.Curve
