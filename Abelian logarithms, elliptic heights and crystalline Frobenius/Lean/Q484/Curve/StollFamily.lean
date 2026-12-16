import Q484.Curve.StollRank
namespace Q484.Curve
open Module MvPolynomial Q484.Rank

/- For a common target Y the maximal index can be selected first.
The geometric hypotheses below are required only at that index. -/
set_option maxHeartbeats 1000000 in
theorem stoll_from_quotient_family
    {k K ρ σ ι A I H B Y X J : Type*}
    [Field k] [Infinite k] [Field K] [Algebra k K] [Fintype ρ] [Fintype ι]
    [AddCommGroup A] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup Y]
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A) (L : A →+ (ρ → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A)))
    (points : I → AddSubgroup A) (lie : I → Submodule k (ρ → k))
    (origin : ∃ i, lie i = ⊥)
    (add : ∀ i j, ∃ s, lie s = lie i ⊔ lie j)
    (faithful : ∀ i j, lie i ≤ lie j → points i ≤ points j)
    (tangent : ∀ i a, a ∈ points i →
      L a ∈ Submodule.span K ((fun v : ρ → k => algebraMap k K ∘ v) '' (lie i : Set (ρ → k))))
    (P : B) (q : I → A →+ Y) (dq : I → (ρ → k) →ₗ[k] H)
    (ker : ∀ h, lie h ≤ LinearMap.ker (dq h))
    (D : I → Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y))) [∀ h, FiniteDimensional ℚ (D h)]
    (G : I → (TensorProduct ℤ ℚ Y) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y)))
    (T : I → (TensorProduct ℤ ℚ Y) → Submodule k ((σ → k) × (ρ → k))) (idx : I → (TensorProduct ℤ ℚ Y) → I)
    (Z : I → (TensorProduct ℤ ℚ Y) → Submodule k H)
    (data : ∀ h, ∀ b₀ ∈ ((rationalTensor Y).comp (q h)) '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T h b₀) ∧
      (∀ w, ((0 : σ → k),w) ∈ T h b₀ ↔ w ∈ lie (idx h b₀)) ∧
      (∃ (n : ℕ) (N : Matrix ρ (Option ι) (MvPolynomial (Fin n) k)) (u : Fin n → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T h b₀ → ∃ v : Fin n → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G h b₀) ∧
      (∀ a ∈ Z h b₀, ∃ w, ((0 : σ → k),w) ∈ T h b₀ ∧ dq h w = a) ∧
      (finrank k (Z h b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y), ((0 : B),w) ∈ G h b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G h b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y), (∀ b w, (b,w) ∈ G h b₀ ↔ f b = w) → f ∈ D h)) :
    ∃ h, (points h : Set A) ⊆ logPreimage Γ L K ∧
      (∀ i, (∀ v ∈ lie i, algebraMap k K ∘ v ∈ columnsAt M x) → points i ≤ points h) ∧
      ∀ [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (f : X → A)
    (hf : Continuous f) (hq : Continuous (q h)) (surj : Function.Surjective (q h))
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (translate : ∀ z, Continuous (fun y : Y => y - z))
    (v : Y → J → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (degree : ℕ)
    (divisor : ∀ l : (J → k) →ₗ[k] k, (∃ x, l (v (q h (f x))) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (q h (f x))) = 0) ∧
        ∑ x ∈ D.support, D x = degree)
    (c : ℝ) (hc : 1 ≤ c)
    (ggk : ∀ Δ : AddSubgroup Y,
      FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y '' (Δ : Set Y))) →
      ∃ (points : Finset Y) (group : Y → AddSubgroup Y),
        (points.card : ℝ) ≤ c ^ (1 + finrank ℚ (Submodule.span ℚ
          (rationalTensor Y '' (Δ : Set Y)))) ∧
        (∀ y ∈ Set.range (q h ∘ f) ∩ (Δ : Set Y), ∃ z ∈ points, y - z ∈ group z) ∧
        ∀ z ∈ points, IsClosed (group z : Set Y) ∧ IsConnected (group z : Set Y) ∧
          ∀ y : Y, y - z ∈ group z → y ∈ Set.range (q h ∘ f)),
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + finrank ℚ (D h)) := by
  obtain ⟨h,sub,mx,finite,rank⟩ := finite_rank_from_tangents M hx Γ L spans points lie
    origin add faithful tangent P (fun i => (rationalTensor Y).comp (q i)) dq ker D G T idx Z data
  refine ⟨h,sub,mx,?_⟩
  intro _ _ _ _ f hf hq surj curve dim generate translate v nonzero separate degree divisor c hc ggk
  apply stoll_apply_ggk Γ L f (q h) hf hq surj curve dim generate translate v nonzero separate
    degree _ divisor c hc ggk
  · rw [Set.image_image]
    exact finite
  · rw [Set.image_image]
    exact rank

end Q484.Curve
