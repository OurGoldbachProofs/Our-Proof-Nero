import Q484.Curve.HighQuotient
import Q484.Curve.StollSchemeGGK
import Q484.Curve.StollProjective
import Q484.Curve.StollLinearDegree

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 4000000 in
theorem stoll_high_quotient
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K ρ σ ι₀ I B J : Type} [Field K] [Algebra k K] [Fintype ρ] [Fintype ι₀] [Fintype J]
    [AddCommGroup B] [Module ℚ B]
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (hy : 1 < topologicalKrullDim Y.variety.left)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (M : Matrix ρ ι₀ (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A.points) (L : A.points →+ (ρ → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A.points)))
    (H : AbelianVariety k) (inc : H.variety ⟶ A.variety) [IsMonHom inc]
    (pb : IsPullback inc.left H.variety.hom π.left Y.origin.left)
    (coord : lieSpace A.variety A.origin ≃ₗ[k] (ρ → k))
    (d r : I → ℕ)
    (split : lieSpace A.variety A.origin ≃ₗ[k] (∀ i, Fin (d i) → k))
    (b : lieSpace H.variety H.origin ≃ₗ[k] (∀ i : {i // d i ≤ r i}, Fin (d i.val) → k))
    (high : ∀ x (i : {i // d i ≤ r i}), split (factorDifferential A H inc x) i.val = b x i)
    (low : ∀ x i, r i < d i → split (factorDifferential A H inc x) i = 0)
    [Algebra.IsAlgebraic ℚ k]
    (W : ∀ i, Submodule K (Fin (d i) → K))
    (compare : ∀ v, algebraMap k K ∘ coord v ∈ Submodule.span K (L '' (Γ : Set A.points)) ↔ ∀ i, algebraMap k K ∘ split v i ∈ W i)
    (stable : ∀ i (σ : k ≃ₐ[ℚ] k) (v : Fin (d i) → k),
      algebraMap k K ∘ v ∈ W i → algebraMap k K ∘ (σ ∘ v) ∈ W i)
    (rank : ∀ i, finrank K (W i) = min (r i) (d i))
    (project : ∀ i (v : Fin (d i) → k), v ≠ 0 →
      (∃ q : Fin (d i) → ℚ, v = algebraMap ℚ k ∘ q) →
      finrank K ((W i).map (Submodule.span K {algebraMap k K ∘ v}).mkQ) =
        min (r i) (d i - 1))
    (P : B)
    (D : Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points))) [FiniteDimensional ℚ D]
    (G : (TensorProduct ℤ ℚ Y.points) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y.points)))
    (T : (TensorProduct ℤ ℚ Y.points) → Submodule k ((σ → k) × (ρ → k)))
    (Z : (TensorProduct ℤ ℚ Y.points) → Submodule k (lieSpace Y.variety Y.origin))
    (data : ∀ b₀ ∈ ((rationalTensor Y.points).comp (mapPoints A Y π)) '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T b₀) ∧
        (∃ (n : ℕ) (N : Matrix ρ (Option ι₀) (MvPolynomial (Fin n) k)) (u : Fin n → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T b₀ → ∃ v : Fin n → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G b₀) ∧
      (∀ a ∈ Z b₀, ∃ w, ((0 : σ → k),w) ∈ T b₀ ∧ factorDifferential Y A π (coord.symm w) = a) ∧
      (finrank k (Z b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y.points), ((0 : B),w) ∈ G b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points), (∀ b w, (b,w) ∈ G b₀ ↔ f b = w) → f ∈ D))
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, Algebra k (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))
    (res : ∀ x : Pts, stollStalk C x →ₐ[k] k) (param : ∀ x, res x (uniformizer x) = 0)
    (principal : C.left.functionFieldˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (mul : ∀ a b, principal (a * b) = principal a + principal b)
    (normalized : ∀ x (u : (stollStalk C x)ˣ) (n : ℕ) (r : C.left.functionFieldˣ),
      r.val = algebraMap (stollStalk C x) C.left.functionField (u.val * uniformizer x ^ n) → principal r x = n)
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v) (w : J → C.left.functionField)
    (chart : ∀ x i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) C.left.functionField u = w j / w i ∧ res x u = v (mapPoints A Y π (stollCurvePoints C A f x)) j / v (mapPoints A Y π (stollCurvePoints C A f x)) i) :
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = principal (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (finrank k (lieSpace Y.variety Y.origin))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ D) := by
  classical
  letI := stoll_points_t1 Y
  letI := stoll_points_irreducible C
  obtain ⟨hf,hq,surj,tr⟩ := stoll_scheme_maps C A Y f π
  obtain ⟨curve,dim⟩ := stoll_scheme_dimensions C Y hxC hy
  have generate := stoll_scheme_generate C A f gen
  let q := mapPoints A Y π
  let e := stollCurvePoints C A f
  obtain ⟨R,href,divisor⟩ := stoll_projective_divisor C uniformizer irr res param principal
    productFormula mul normalized w (fun x => v (q (e x))) (fun x => embedding.1 _) chart
  refine ⟨R,href,?_⟩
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
  let V := (Submodule.span K (L '' (Γ : Set A.points))).restrictScalars k |>.comap
    ({ toFun := fun v => algebraMap k K ∘ coord v
       map_add' := by intro x y; ext j; simp
       map_smul' := by intro a x; ext j; simp [Algebra.smul_def] } :
      lieSpace A.variety A.origin →ₗ[k] (ρ → K))
  letI : IsAlgClosure ℚ k := ⟨inferInstance, inferInstance⟩
  letI : IsGalois ℚ k := by infer_instance
  have fixed (z : k) (hz : ∀ σ : k ≃ₐ[ℚ] k, σ z = z) : ∃ q : ℚ, algebraMap ℚ k q = z := by
    change z ∈ (⊥ : IntermediateField ℚ k)
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ k),
      IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hz σ
  have eqV := jacobianHighFactors d r A H inc split b high low fixed V W compare stable rank project
  let dq := (factorDifferential Y A π).comp coord.symm.toLinearMap
  have kill (w : ρ → k) (hw : algebraMap k K ∘ w ∈ columnsAt M x) : dq w = 0 := by
    have hm : coord.symm w ∈ V := by
      change algebraMap k K ∘ coord (coord.symm w) ∈ Submodule.span K (L '' (Γ : Set A.points))
      rwa [coord.apply_symm_apply,← spans]
    rw [eqV] at hm
    obtain ⟨u,hu⟩ := hm
    change factorDifferential Y A π (coord.symm w) = 0
    rw [← hu]
    exact highQuotientZero H A Y inc π pb u
  obtain ⟨m,chartY,hchartY⟩ := Y.exists_goodParameters
  letI : FiniteDimensional k (lieSpace Y.variety Y.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv Y chartY hchartY).toLinearMap
      (lieParameterEquiv Y chartY hchartY).injective
  let U := fun y => (T y).comap (LinearMap.inr k (σ → k) (ρ → k))
  have hr : FiniteDimensional ℚ (Submodule.span ℚ
      (rationalTensor Y.points '' (q '' logPreimage Γ L K))) ∧
      finrank ℚ (Submodule.span ℚ (rationalTensor Y.points '' (q '' logPreimage Γ L K))) ≤ finrank ℚ D := by
    rw [Set.image_image]
    apply vertical_evaluation_bound M hx D P _ U G
    · intro y hy
      obtain ⟨onto,⟨n,N,u,hu,base,extra,param⟩,_⟩ := data y hy
      apply projection_fibre_bound M x (T y) _ onto (fun w hw => hw)
      intro y' z hmem
      obtain ⟨t,hb,hl⟩ := param y' z hmem
      exact augmented_tangent_rank M x N u hu base extra y' z t hb hl
    · exact fun y hy => (data y hy).2.2.1
    · intro y hy
      obtain ⟨_,_,_,lift,torsion,onto,recognize⟩ := data y hy
      exact vertical_isogeny M x D (T y) (U y) dq (Z y) (G y)
        (fun _ h => h) lift (fun hi w hw => kill w (hi w hw)) torsion onto recognize
  exact stoll_apply_uniform_ggk ggk Y _ pol Γ L e q hf hq surj closed curve dim
    generate v embedding.1 embedding.2.1 _ _ divisor hr.1 hr.2

end Q484.Curve

