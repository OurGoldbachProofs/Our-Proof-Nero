import Q484.Curve.SigmaBlocks

namespace Q484.Curve
noncomputable section

variable {A K V R B E : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup R] [Module ℚ R]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup E] [Module ℚ E] {m : ℕ}

/-- Evaluation of a geometric endomorphism at a given rationalized point. -/
def sigmaPointEval (action : E →ₗ[ℚ] B →ₗ[ℚ] TensorProduct ℤ ℚ A) (b : B) :
    E →ₗ[ℚ] TensorProduct ℤ ℚ A :=
  action.flip b

/-- Coordinate restrictions determine the entire graph map on the product. -/
theorem sigma_expand_coordinates (action : E →ₗ[ℚ] B →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (φ : (Fin m → B) →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (restrict : ∀ i : Fin m, ∃ u : E, ∀ z : B, action u z = φ (Pi.single i z)) :
    ∃ u : Fin m → E, ∀ b : Fin m → B, ∑ i, sigmaPointEval action (b i) (u i) = φ b := by
  choose u hu using restrict
  refine ⟨u, fun b => ?_⟩
  have he : ∑ i : Fin m, Pi.single i (b i) = b := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    · simp
  calc
    _ = ∑ i : Fin m, φ (Pi.single i (b i)) :=
      Finset.sum_congr rfl (fun i _ => hu i (b i))
    _ = φ b := by rw [← map_sum, he]

/-- §12.5. The geometric input on the graph is only that each coordinate
restriction comes from an endomorphism. The same coefficients work at
every point of the product, in particular at the chosen generating tuple. -/
theorem sigma_graph_cover_of_coordinates
    (Γ : AddSubgroup A) (L : A →+ V) (b : Fin m → B)
    (action : E →ₗ[ℚ] B →ₗ[ℚ] TensorProduct ℤ ℚ A) (inc : R →ₗ[ℚ] E)
    (G : A → Submodule ℚ ((Fin m → B) × TensorProduct ℤ ℚ A))
    (lift : ∀ x ∈ logPreimage Γ L K, (b, Rank.rationalTensor A x) ∈ G x)
    (onto : ∀ x ∈ logPreimage Γ L K, ∀ y, ∃ w, (y,w) ∈ G x)
    (ker : ∀ x ∈ logPreimage Γ L K, ∀ w, (0,w) ∈ G x → w = 0)
    (restrict : ∀ x ∈ logPreimage Γ L K, ∀ φ : (Fin m → B) →ₗ[ℚ] TensorProduct ℤ ℚ A,
      (∀ y w, (y,w) ∈ G x ↔ φ y = w) →
      ∀ i : Fin m, ∃ u : E, ∀ z : B, action u z = φ (Pi.single i z))
    (rows : ∀ u : Fin m → E, ∀ x ∈ logPreimage Γ L K,
      ∑ i, action (u i) (b i) = Rank.rationalTensor A x → ∀ i, u i ∈ LinearMap.range inc) :
    ∀ x ∈ logPreimage Γ L K, ∃ t : ℕ, 0 < t ∧
      ∃ v : Fin m → R, ∑ i, action (inc (v i)) (b i) = Rank.rationalTensor A (t • x) := by
  refine sigma_graph_cover Γ L b (fun i => (sigmaPointEval action (b i)).comp inc)
    (fun i => sigmaPointEval action (b i)) inc (fun _ _ => rfl) G lift onto ker ?_ rows
  intro x hx φ hφ
  obtain ⟨u, hu⟩ := sigma_expand_coordinates action φ (restrict x hx φ hφ)
  exact ⟨u, hu b⟩

end
end Q484.Curve
