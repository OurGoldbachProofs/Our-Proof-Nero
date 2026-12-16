import Q484.Curve.StollPolarProjective
import Q484.Curve.AugmentedIsogeny

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

noncomputable def stollHomSpace (B Y : AbelianVariety k) :
    Submodule ℚ (B.points → TensorProduct ℤ ℚ Y.points) :=
  Submodule.span ℚ {u | ∃ (f : B.variety ⟶ Y.variety) (_ : IsMonHom f),
    u = rationalTensor Y.points ∘ mapPoints B Y f}

theorem stoll_hom_rank (B Y : AbelianVariety k) (P : B.points)
    [FiniteDimensional ℚ (stollHomSpace B Y)] (S : Set Y.points)
    (lift : ∀ y ∈ S, ∃ (f : B.variety ⟶ Y.variety) (_ : IsMonHom f) (n : ℕ),
      0 < n ∧ mapPoints B Y f P = n • y) :
    FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y.points '' S)) ∧
    finrank ℚ (Submodule.span ℚ (rationalTensor Y.points '' S)) ≤ finrank ℚ (stollHomSpace B Y) := by
  let ev : stollHomSpace B Y →ₗ[ℚ] TensorProduct ℤ ℚ Y.points :=
    (LinearMap.proj P).comp (stollHomSpace B Y).subtype
  have h : Submodule.span ℚ (rationalTensor Y.points '' S) ≤ LinearMap.range ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨f,mf,n,hn,he⟩ := lift y hy
    have mem : (n : ℚ) • rationalTensor Y.points y ∈ LinearMap.range ev := by
      refine ⟨⟨_,Submodule.subset_span (show rationalTensor Y.points ∘ mapPoints B Y f ∈
        {u | ∃ (g : B.variety ⟶ Y.variety) (_ : IsMonHom g), u = rationalTensor Y.points ∘ mapPoints B Y g}
        from ⟨f,mf,rfl⟩)⟩,?_⟩
      change rationalTensor Y.points (mapPoints B Y f P) = _
      rw [he,map_nsmul,Nat.cast_smul_eq_nsmul]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    change rationalTensor Y.points y ∈ LinearMap.range ev
    simpa only [inv_smul_smul₀ hnq] using (LinearMap.range ev).smul_mem (n : ℚ)⁻¹ mem
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le ev)⟩
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 2400000 in
theorem stoll_projective_rank
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K ρ J : Type} [Field K] [Fintype J]
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (hy : 1 < topologicalKrullDim Y.variety.left)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (Γ : AddSubgroup A.points) (L : A.points →+ (ρ → K)) (r : ℕ)
    (hr : FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ∧
      finrank ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ≤ r)
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v) :
    ∃ w : J → C.left.functionField, ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (finrank k (lieSpace Y.variety Y.origin))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + r) := by
  classical
  letI := stoll_points_t1 Y
  letI := stoll_points_irreducible C
  obtain ⟨hf,hq,surj,tr⟩ := stoll_scheme_maps C A Y f π
  obtain ⟨curve,dim⟩ := stoll_scheme_dimensions C Y hxC hy
  have generate := stoll_scheme_generate C A f gen
  let q := mapPoints A Y π
  let e := stollCurvePoints C A f
  have param (x : Pts) : stollResidue C x (uniformizer x) = 0 := by
    have sur : Function.Surjective (stollResidue C x).toRingHom := fun a =>
      ⟨algebraMap k (stollStalk C x) a,(stollResidue C x).commutes a⟩
    letI := IsLocalHom.of_surjective (stollResidue C x).toRingHom sur
    by_contra h
    exact (irr x).not_isUnit (isUnit_of_map_unit (stollResidue C x).toRingHom (uniformizer x) (isUnit_iff_ne_zero.mpr h))
  obtain ⟨w,chart⟩ := stoll_chart_of_projection C A Y f π v embedding
  obtain ⟨R,href,divisor⟩ := stoll_projective_divisor C uniformizer irr (stollResidue C) param
    (stollPrincipal C hxC uniformizer irr)
    (stollPrincipal_productFormula_existence C hxC uniformizer irr emptySection existsSection)
    (stollPrincipal_mul C hxC uniformizer irr)
    (stollPrincipal_normalized C hxC uniformizer irr) w (fun x => v (q (e x))) (fun x => embedding.1 _) chart
  refine ⟨w,R,href,?_⟩
  have pol := stollVeryAmple_of_embedding Y v embedding
  have closed : IsClosed (Set.range (q ∘ e)) := by
    have eq : q ∘ e = stollCurvePoints C Y (f ≫ π) := by
      funext x
      apply Additive.toMul.injective
      exact Category.assoc x f π
    rw [eq]
    exact stoll_points_closed C Y _
  have irr : IsIrreducible (Set.range (q ∘ e)) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ Pts).image (q ∘ e) (hq.comp hf).continuousOn)
  have inf := stoll_image_infinite (q ∘ e) irr (stoll_moving e q hq surj dim generate)
  refine ⟨stoll_linear_degree_le v (q ∘ e) inf _ divisor,?_⟩
  refine stoll_apply_ggk Γ L e q hf hq surj curve dim generate tr v embedding.1
    embedding.2.1 _ r divisor _ (le_max_left _ _) ?_ hr.1 hr.2
  intro Δ hΔ
  obtain ⟨N,z,H,count,cosets,cover⟩ := ggk.2 k Y _ pol _ closed irr Δ hΔ
  have trivialH (i : Fin N) : H i = ⊥ :=
    stoll_coset_trivial e q hf hq surj curve dim generate (z i) (H i)
      (cosets i).1 (cosets i).2.1 (tr (z i)) (cosets i).2.2
  refine ⟨Finset.univ.image z, fun _ => ⊥, ?_, ?_, ?_⟩
  · have hN : (Finset.univ.image z).card ≤ N := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := z))
    exact (Nat.cast_le.mpr hN).trans (count.trans
      (pow_le_pow_left₀ (ggk.1 _ _).le (le_max_right _ _) _))
  · intro y hy
    rw [cover] at hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    have hm : y - z i ∈ H i := hi.1
    rw [trivialH] at hm
    exact ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hm⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    simpa only [trivialH i] using cosets i

end Q484.Curve













