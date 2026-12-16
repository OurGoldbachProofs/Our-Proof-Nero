import Q484.Curve.BlockGeometry
import Q484.Curve.VerticalIsogeny

namespace Q484.Curve
noncomputable section

variable {A K V R B : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup R] [Module ℚ R]
    [AddCommGroup B] [Module ℚ B] {m : ℕ}

def sigmaEvaluation (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A) :
    (Fin m → R) →ₗ[ℚ] TensorProduct ℤ ℚ A where
  toFun x := ∑ i, f i (x i)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

/-- The projected connected closure gives a rational graph. Its homomorphism
is decomposed into geometric coefficients. The row test on each coefficient
is expressed as membership in the image of the coefficient inclusion. -/
theorem sigma_graph_cover {E : Type*} [AddCommGroup E] [Module ℚ E]
    (Γ : AddSubgroup A) (L : A →+ V) (b : B)
    (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (g : Fin m → E →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (inc : R →ₗ[ℚ] E) (compat : ∀ i u, g i (inc u) = f i u)
    (G : A → Submodule ℚ (B × TensorProduct ℤ ℚ A))
    (lift : ∀ x ∈ logPreimage Γ L K, (b, Rank.rationalTensor A x) ∈ G x)
    (onto : ∀ x ∈ logPreimage Γ L K, ∀ y, ∃ w, (y,w) ∈ G x)
    (ker : ∀ x ∈ logPreimage Γ L K, ∀ w, (0,w) ∈ G x → w = 0)
    (extend : ∀ x ∈ logPreimage Γ L K, ∀ φ : B →ₗ[ℚ] TensorProduct ℤ ℚ A,
      (∀ y w, (y,w) ∈ G x ↔ φ y = w) → ∃ u : Fin m → E, ∑ i, g i (u i) = φ b)
    (rows : ∀ u : Fin m → E, ∀ x ∈ logPreimage Γ L K,
      ∑ i, g i (u i) = Rank.rationalTensor A x → ∀ i, u i ∈ LinearMap.range inc) :
    ∀ x ∈ logPreimage Γ L K, ∃ t : ℕ, 0 < t ∧
      ∃ v : Fin m → R, ∑ i, f i (v i) = Rank.rationalTensor A (t • x) := by
  intro x hx
  obtain ⟨φ,hφ⟩ := rational_graph (G x) (onto x hx) (ker x hx)
  obtain ⟨u,hu⟩ := extend x hx φ hφ
  rw [(hφ b _).mp (lift x hx)] at hu
  have hh : ∀ i, ∃ v, inc v = u i := rows u x hx hu
  choose v hv using hh
  refine ⟨1, by decide, v, ?_⟩
  rw [one_smul, ← hu]
  exact Finset.sum_congr rfl fun i _ => by rw [← hv, compat]

/-- The rational span of the preimage is the external direct sum of the
coefficient spaces, via evaluation. Density supplies trivial kernel. -/
def sigmaDirectSum (Γ : AddSubgroup A) (L : A →+ V)
    (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (dense : ∀ u : Fin m → R, ∑ i, f i (u i) = 0 → u = 0)
    (allowed : ∀ i u, f i u ∈ Submodule.span ℚ
      (Rank.rationalTensor A '' logPreimage Γ L K))
    (cover : ∀ x ∈ logPreimage Γ L K, ∃ t : ℕ, 0 < t ∧
      ∃ v : Fin m → R, ∑ i, f i (v i) = Rank.rationalTensor A (t • x)) :
    (Fin m → R) ≃ₗ[ℚ] Submodule.span ℚ (Rank.rationalTensor A '' logPreimage Γ L K) := by
  have inj : Function.Injective (sigmaEvaluation f) :=
    (injective_iff_map_eq_zero _).mpr dense
  have e : LinearMap.range (sigmaEvaluation f) =
      Submodule.span ℚ (Rank.rationalTensor A '' logPreimage Γ L K) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      change (∑ i, f i (v i)) ∈ _
      exact Submodule.sum_mem _ fun i _ => allowed i (v i)
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht,v,hv⟩ := cover x hx
      change sigmaEvaluation f v = _ at hv
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hv
      exact ⟨(t : ℚ)⁻¹ • v, by rw [map_smul,hv,inv_smul_smul₀ (Nat.cast_ne_zero.mpr ht.ne')]⟩
  exact (LinearEquiv.ofInjective (sigmaEvaluation f) inj).trans (LinearEquiv.ofEq _ _ e)

end
end Q484.Curve
