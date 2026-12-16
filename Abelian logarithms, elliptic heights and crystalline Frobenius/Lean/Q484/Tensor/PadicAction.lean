import Q484.Tensor.WeakApprox

namespace Q484.Tensor
open NumberField IsDedekindDomain UniformSpace
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem exists_padic_map_aux (u : HeightOneSpectrum ℤ) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver u.asIdeal] :
    ∃ f : u.adicCompletion ℚ →+* v.adicCompletion K, Continuous f := by
  have h := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K u v
  let f := Completion.mapRingHom _ h.continuous
  refine ⟨(HeightOneSpectrum.adicCompletion.equiv K v).symm.toRingHom.comp
    (f.comp (HeightOneSpectrum.adicCompletion.equiv ℚ u).toRingHom), ?_⟩
  exact (HeightOneSpectrum.adicCompletion.uniformEquiv K v).symm.continuous.comp
    (Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.uniformEquiv ℚ u).continuous)

theorem exists_padic_map (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ f : ℚ_[p] →+* v.adicCompletion K, Continuous f := by
  let u : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast
      (Fact.out : p.Prime).ne_zero)).mpr (Nat.prime_iff_prime_int.mp Fact.out),
      by simp [(Fact.out : p.Prime).ne_zero]⟩
  haveI : v.asIdeal.LiesOver u.asIdeal := by
    change v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
    infer_instance
  have he : (Rat.HeightOneSpectrum.primesEquiv u).val = p := by
    change Rat.HeightOneSpectrum.natGenerator u = p
    have h := Rat.HeightOneSpectrum.span_natGenerator u
    change Ideal.span _ = Ideal.map _ (Ideal.span {(p : ℤ)}) at h
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    exact Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp h)
  obtain ⟨f, hf⟩ := exists_padic_map_aux u v
  haveI : Fact (Rat.HeightOneSpectrum.primesEquiv u).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv u).property⟩
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv u
  have hh : ∃ g : ℚ_[(Rat.HeightOneSpectrum.primesEquiv u).val] →+* v.adicCompletion K,
      Continuous g := ⟨f.comp e.symm.toAlgEquiv.toRingEquiv.toRingHom, hf.comp e.symm.continuous⟩
  let P := fun (n : ℕ) (h : Fact n.Prime) =>
    ∃ g : ℚ_[n] →+* v.adicCompletion K, Continuous g
  have transport : ∀ (n : ℕ) (h : Fact n.Prime), n = p → P n h → P p inferInstance := by
    intro n h hn
    subst n
    exact id
  exact transport _ _ he hh

open scoped TensorProduct in
theorem padic_completion_finite (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [Algebra ℚ_[p] (v.adicCompletion K)] [ContinuousSMul ℚ_[p] (v.adicCompletion K)] :
    Module.Finite ℚ_[p] (v.adicCompletion K) := by
  let Φ : ℚ_[p] ⊗[ℚ] K →ₗ[ℚ_[p]] v.adicCompletion K :=
    (Algebra.TensorProduct.lift (Algebra.algHom ℚ_[p] ℚ_[p] (v.adicCompletion K))
      (Algebra.algHom ℚ K (v.adicCompletion K)) (fun _ _ => mul_comm ..)).toLinearMap
  have h : DenseRange Φ := by
    apply (v.denseRange_algebraMap K).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] x, by simp [Φ, Algebra.algHom]⟩
  apply Module.Finite.of_surjective Φ
  rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.isClosed_of_finiteDimensional.closure_eq]
  exact h.closure_range

theorem padic_completion_action (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ _ : Algebra ℚ_[p] (v.adicCompletion K), ContinuousSMul ℚ_[p] (v.adicCompletion K) := by
  obtain ⟨f, hf⟩ := exists_padic_map p v
  letI := f.toAlgebra
  refine ⟨f.toAlgebra, ⟨?_⟩⟩
  exact (hf.comp continuous_fst).mul continuous_snd

end
end Q484.Tensor
