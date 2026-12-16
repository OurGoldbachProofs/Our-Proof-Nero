import Q484.Tensor.FinitePlaces

namespace Q484.Tensor
open NumberField Module IsDedekindDomain
open scoped TensorProduct

-- Weak approximation makes the simultaneous scalar extension surjective.
theorem completion_sum_le {K B : Type*} [Field K] [NumberField K]
    [NontriviallyNormedField B] [CompleteSpace B] [Algebra ℚ B]
    {ι : Type*} [Fintype ι] (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra B (L i)]
    [∀ i, Algebra ℚ (L i)] [∀ i, IsScalarTower ℚ K (L i)]
    [∀ i, IsScalarTower ℚ B (L i)] [∀ i, Module.Finite B (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, T2Space (L i)]
    [∀ i, IsTopologicalAddGroup (L i)] [∀ i, ContinuousSMul B (L i)]
    (hdense : DenseRange (fun x : K => fun i => algebraMap K (L i) x)) :
    (∑ i, finrank B (L i)) ≤ finrank ℚ K := by
  let φ (i : ι) : B ⊗[ℚ] K →ₗ[B] L i :=
    (Algebra.TensorProduct.lift (Algebra.algHom B B (L i))
      (Algebra.algHom ℚ K (L i)) (fun _ _ => mul_comm ..)).toLinearMap
  let Φ := LinearMap.pi φ
  have h : DenseRange Φ := by
    apply hdense.mono
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[ℚ] x, ?_⟩
    funext i
    change φ i (1 ⊗ₜ[ℚ] x) = _
    simp [φ, Algebra.algHom]
  have hs : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.isClosed_of_finiteDimensional.closure_eq]
    exact h.closure_range
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype, Module.finrank_baseChange] at hh
  exact hh

theorem completion_eq_ef (K : Type*) [Field K] [NumberField K]
    (p : Ideal ℤ) [p.IsMaximal] (hp : p ≠ ⊥)
    (deg : ↥(primesOverFinset p (𝓞 K)) → ℕ)
    (hsum : (∑ w, deg w) ≤ finrank ℚ K)
    (hlower : ∀ w, p.ramificationIdx' w.val * p.inertiaDeg' w.val ≤ deg w)
    (w : ↥(primesOverFinset p (𝓞 K))) :
    deg w = p.ramificationIdx' w.val * p.inertiaDeg' w.val := by
  have he := Ideal.sum_ramification_inertia (𝓞 K) ℚ K hp
  rw [← Finset.sum_attach] at he
  apply le_antisymm _ (hlower w)
  by_contra! h
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hlower i)
    ⟨w, Finset.mem_univ _, h⟩
  exact (not_lt_of_ge hsum) (he ▸ ht)

end Q484.Tensor
