import Q484.Curve.FiniteRank
import Q484.Curve.StollGGK

namespace Q484.Curve
open Module MvPolynomial Q484.Rank

/- Fixed-quotient version of finite_rank_from_tangents. The kernel
condition follows from maximality of the chosen subvariety. -/
set_option maxHeartbeats 800000 in
theorem stoll_from_tangents
    {k K ρ σ ι A I H B X Y J : Type*}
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
    (P : B) (q : A →+ Y) (dq : (ρ → k) →ₗ[k] H)
    (quotient : ∀ h, (∀ v ∈ lie h, algebraMap k K ∘ v ∈ columnsAt M x) →
      (∀ i, (∀ v ∈ lie i, algebraMap k K ∘ v ∈ columnsAt M x) → points i ≤ points h) →
      q.ker = points h)
    (ker : ∀ h, q.ker = points h → lie h ≤ LinearMap.ker dq)
    (D : Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y))) [FiniteDimensional ℚ D]
    (G : (TensorProduct ℤ ℚ Y) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y)))
    (T : (TensorProduct ℤ ℚ Y) → Submodule k ((σ → k) × (ρ → k))) (idx : (TensorProduct ℤ ℚ Y) → I)
    (Z : (TensorProduct ℤ ℚ Y) → Submodule k H)
    (data : ∀ b₀ ∈ ((rationalTensor Y).comp q) '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T b₀) ∧
      (∀ w, ((0 : σ → k),w) ∈ T b₀ ↔ w ∈ lie (idx b₀)) ∧
      (∃ (n : ℕ) (N : Matrix ρ (Option ι) (MvPolynomial (Fin n) k)) (u : Fin n → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T b₀ → ∃ v : Fin n → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G b₀) ∧
      (∀ a ∈ Z b₀, ∃ w, ((0 : σ → k),w) ∈ T b₀ ∧ dq w = a) ∧
      (finrank k (Z b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y), ((0 : B),w) ∈ G b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y), (∀ b w, (b,w) ∈ G b₀ ↔ f b = w) → f ∈ D))
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (f : X → A)
    (hf : Continuous f) (hq : Continuous q) (surj : Function.Surjective q)
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (translate : ∀ z, Continuous (fun y : Y => y - z))
    (v : Y → J → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (degree : ℕ)
    (divisor : ∀ l : (J → k) →ₗ[k] k, (∃ x, l (v (q (f x))) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (q (f x))) = 0) ∧
        ∑ x ∈ D.support, D x = degree)
    (c : ℝ) (hc : 1 ≤ c)
    (ggk : ∀ Δ : AddSubgroup Y,
      FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y '' (Δ : Set Y))) →
      ∃ (points : Finset Y) (group : Y → AddSubgroup Y),
        (points.card : ℝ) ≤ c ^ (1 + finrank ℚ (Submodule.span ℚ
          (rationalTensor Y '' (Δ : Set Y)))) ∧
        (∀ y ∈ Set.range (q ∘ f) ∩ (Δ : Set Y), ∃ z ∈ points, y - z ∈ group z) ∧
        ∀ z ∈ points, IsClosed (group z : Set Y) ∧ IsConnected (group z : Set Y) ∧
          ∀ y : Y, y - z ∈ group z → y ∈ Set.range (q ∘ f)) :
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + finrank ℚ D) := by
  obtain ⟨h,hh,_,mx⟩ := maximal_lie_subgroup M hx Γ L spans points lie origin add faithful tangent
  have largest (i) (hi : ∀ w ∈ lie i, algebraMap k K ∘ w ∈ columnsAt M x) :=
    mx i (fun w hw => (algebraic_part_test M hx w).mp (hi w hw))
  have killed := ker h (quotient h hh (fun i hi => (largest i hi).2))
  have hr : FiniteDimensional ℚ (Submodule.span ℚ
      (rationalTensor Y '' (q '' logPreimage Γ L K))) ∧
      finrank ℚ (Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K))) ≤ finrank ℚ D := by
    rw [Set.image_image]
    apply vertical_evaluation_bound M hx D P _ (fun y => lie (idx y)) G
    · intro Y hY
      obtain ⟨onto,vert,⟨n,N,u,hu,base,extra,param⟩,_⟩ := data Y hY
      apply projection_fibre_bound M x (T Y) _ onto (fun w hw => (vert w).mpr hw)
      intro y z hmem
      obtain ⟨v,hb,hl⟩ := param y z hmem
      exact augmented_tangent_rank M x N u hu base extra y z v hb hl
    · exact fun Y hY => (data Y hY).2.2.2.1
    · intro Y hY
      obtain ⟨_,vert,_,_,lift,torsion,onto,recognize⟩ := data Y hY
      exact vertical_isogeny M x D (T Y) (lie (idx Y)) dq (Z Y) (G Y)
        (fun w => (vert w).mp) lift (fun hi => (largest _ hi).1.trans killed)
        torsion onto recognize
  
  
  exact stoll_apply_ggk Γ L f q hf hq surj curve dim generate translate v nonzero separate degree _ divisor c hc ggk hr.1 hr.2

end Q484.Curve

