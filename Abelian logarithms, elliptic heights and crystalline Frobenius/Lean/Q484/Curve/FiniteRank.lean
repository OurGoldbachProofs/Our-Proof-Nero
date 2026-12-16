import Q484.Curve.MaximalLie
import Q484.Curve.AugmentedTangent
import Q484.Curve.VerticalIsogeny

namespace Q484.Curve
open Module MvPolynomial

/-- §12.1. Pick the maximal subgroup, then apply the augmented test
and the rational graph argument to each projected point. The data
indexed by h describe the quotient by that particular subgroup. -/
theorem finite_rank_from_tangents
    {k K ρ σ ι A I H B W : Type*}
    [Field k] [Infinite k] [Field K] [Algebra k K] [Fintype ρ] [Fintype ι]
    [AddCommGroup A] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A) (L : A →+ (ρ → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A)))
    (points : I → AddSubgroup A) (lie : I → Submodule k (ρ → k))
    (origin : ∃ i, lie i = ⊥)
    (add : ∀ i j, ∃ s, lie s = lie i ⊔ lie j)
    (faithful : ∀ i j, lie i ≤ lie j → points i ≤ points j)
    (tangent : ∀ i a, a ∈ points i →
      L a ∈ Submodule.span K ((fun v : ρ → k => algebraMap k K ∘ v) '' (lie i : Set (ρ → k))))
    (P : B) (rat : I → A →+ W) (dq : I → (ρ → k) →ₗ[k] H)
    (ker : ∀ h, lie h ≤ LinearMap.ker (dq h))
    (D : I → Submodule ℚ (B →ₗ[ℚ] W)) [∀ h, FiniteDimensional ℚ (D h)]
    (G : I → W → Submodule ℚ (B × W))
    (T : I → W → Submodule k ((σ → k) × (ρ → k))) (idx : I → W → I)
    (Z : I → W → Submodule k H)
    (data : ∀ h, ∀ Y ∈ rat h '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T h Y) ∧
      (∀ w, ((0 : σ → k),w) ∈ T h Y ↔ w ∈ lie (idx h Y)) ∧
      (∃ (n : ℕ) (N : Matrix ρ (Option ι) (MvPolynomial (Fin n) k)) (u : Fin n → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T h Y → ∃ v : Fin n → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • Y) ∈ G h Y) ∧
      (∀ a ∈ Z h Y, ∃ w, ((0 : σ → k),w) ∈ T h Y ∧ dq h w = a) ∧
      (finrank k (Z h Y) = 0 → ∀ w : W, ((0 : B),w) ∈ G h Y →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G h Y) ∧
      (∀ f : B →ₗ[ℚ] W, (∀ b w, (b,w) ∈ G h Y ↔ f b = w) → f ∈ D h)) :
    ∃ h, (points h : Set A) ⊆ logPreimage Γ L K ∧
      (∀ i, (∀ v ∈ lie i, algebraMap k K ∘ v ∈ columnsAt M x) → points i ≤ points h) ∧
      FiniteDimensional ℚ (Submodule.span ℚ (rat h '' logPreimage Γ L K)) ∧
      finrank ℚ (Submodule.span ℚ (rat h '' logPreimage Γ L K)) ≤ finrank ℚ (D h) := by
  obtain ⟨h,_,sub,mx⟩ := maximal_lie_subgroup M hx Γ L spans points lie origin add faithful tangent
  have largest (i) (hi : ∀ v ∈ lie i, algebraMap k K ∘ v ∈ columnsAt M x) :=
    mx i (fun v hv => (algebraic_part_test M hx v).mp (hi v hv))
  refine ⟨h,sub,fun i hi => (largest i hi).2,?_⟩
  apply vertical_evaluation_bound M hx (D h) P _ (fun y => lie (idx h y)) (G h)
  · intro Y hY
    obtain ⟨onto,vert,⟨n,N,u,hu,base,extra,param⟩,_⟩ := data h Y hY
    apply projection_fibre_bound M x (T h Y) _ onto (fun w hw => (vert w).mpr hw)
    intro y z hmem
    obtain ⟨v,hb,hl⟩ := param y z hmem
    exact augmented_tangent_rank M x N u hu base extra y z v hb hl
  · exact fun Y hY => (data h Y hY).2.2.2.1
  · intro Y hY
    obtain ⟨_,vert,_,_,lift,torsion,onto,recognize⟩ := data h Y hY
    exact vertical_isogeny M x (D h) (T h Y) (lie (idx h Y)) (dq h) (Z h Y) (G h Y)
      (fun w => (vert w).mp) lift (fun hi => (largest _ hi).1.trans (ker h))
      torsion onto recognize

end Q484.Curve

