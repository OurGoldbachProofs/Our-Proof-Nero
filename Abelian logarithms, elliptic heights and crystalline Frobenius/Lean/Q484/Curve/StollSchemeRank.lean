import Q484.Curve.StollSchemeGGK
import Q484.Curve.StollDivisor

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 2400000 in
theorem stoll_scheme_from_tangents
    {ample : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (B : AbelianVariety k), (Set B.points → ℕ) → Prop}
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform ample c)
    {K ρ σ ι₀ I H B J : Type} [Field K] [Algebra k K] [Fintype ρ] [Fintype ι₀]
    [AddCommGroup H] [Module k H] [FiniteDimensional k H]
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
    (points : I → AddSubgroup A.points) (lie : I → Submodule k (ρ → k))
    (origin : ∃ i, lie i = ⊥)
    (add : ∀ i j, ∃ s, lie s = lie i ⊔ lie j)
    (faithful : ∀ i j, lie i ≤ lie j → points i ≤ points j)
    (tangent : ∀ i a, a ∈ points i →
      L a ∈ Submodule.span K ((fun v : ρ → k => algebraMap k K ∘ v) '' (lie i : Set (ρ → k))))
    (P : B) (dq : (ρ → k) →ₗ[k] H)
    (quotient : ∀ h, (∀ v ∈ lie h, algebraMap k K ∘ v ∈ columnsAt M x) →
      (∀ i, (∀ v ∈ lie i, algebraMap k K ∘ v ∈ columnsAt M x) → points i ≤ points h) →
      (mapPoints A Y π).ker = points h)
    (ker : ∀ h, (mapPoints A Y π).ker = points h → lie h ≤ LinearMap.ker dq)
    (D : Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points))) [FiniteDimensional ℚ D]
    (G : (TensorProduct ℤ ℚ Y.points) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y.points)))
    (T : (TensorProduct ℤ ℚ Y.points) → Submodule k ((σ → k) × (ρ → k))) (idx : (TensorProduct ℤ ℚ Y.points) → I)
    (Z : (TensorProduct ℤ ℚ Y.points) → Submodule k H)
    (data : ∀ b₀ ∈ ((rationalTensor Y.points).comp (mapPoints A Y π)) '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T b₀) ∧
      (∀ w, ((0 : σ → k),w) ∈ T b₀ ↔ w ∈ lie (idx b₀)) ∧
      (∃ (n : ℕ) (N : Matrix ρ (Option ι₀) (MvPolynomial (Fin n) k)) (u : Fin n → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T b₀ → ∃ v : Fin n → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G b₀) ∧
      (∀ a ∈ Z b₀, ∃ w, ((0 : σ → k),w) ∈ T b₀ ∧ dq w = a) ∧
      (finrank k (Z b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y.points), ((0 : B),w) ∈ G b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points), (∀ b w, (b,w) ∈ G b₀ ↔ f b = w) → f ∈ D))
    (deg : Set Y.points → ℕ) (pol : ample k Y deg)
    (v : Y.points → J → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    [Algebra k C.left.functionField]
    (R : Pts →₀ ℤ) (principal : C.left.functionFieldˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (s : ((J → k) →ₗ[k] k) →ₗ[k] C.left.functionField)
    (zero : ∀ l, s l = 0 → ∀ x, l (v (mapPoints A Y π (stollCurvePoints C A f x))) = 0)
    (regular : ∀ l (r : C.left.functionFieldˣ), s l = r.val →
      ∀ x, 0 ≤ R x + principal r x)
    (evaluate : ∀ l (r : C.left.functionFieldˣ), s l = r.val →
      ∀ x, R x + principal r x = 0 ↔ l (v (mapPoints A Y π (stollCurvePoints C A f x))) ≠ 0) :
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (finrank k (lieSpace Y.variety Y.origin))
        (deg (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ D) := by
  classical
  letI := stoll_points_t1 Y
  letI := stoll_points_irreducible C
  obtain ⟨hf,hq,surj,tr⟩ := stoll_scheme_maps C A Y f π
  obtain ⟨curve,dim⟩ := stoll_scheme_dimensions C Y hxC hy
  have generate := stoll_scheme_generate C A f gen
  let q := mapPoints A Y π
  let e := stollCurvePoints C A f
  have divisor := stoll_section_divisor C R principal productFormula s
    (fun x => v (q (e x))) zero regular evaluate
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
  refine stoll_from_tangents M hx Γ L spans points lie origin add faithful tangent
    P q dq quotient ker D G T idx Z data e hf hq surj curve dim generate tr v nonzero
    separate _ divisor _ (le_max_left _ _) ?_
  intro Δ hΔ
  obtain ⟨N,z,H,count,cosets,cover⟩ := ggk.2 k Y deg pol _ closed irr Δ hΔ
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


