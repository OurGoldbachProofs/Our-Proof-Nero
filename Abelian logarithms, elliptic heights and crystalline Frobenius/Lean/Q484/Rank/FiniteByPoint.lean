import Q484.Rank.EndTensor

namespace Q484.Rank

theorem exists_nontorsion (G : Type*) [AddCommGroup G]
    [Nontrivial (TensorProduct ℤ ℚ G)] : ∃ x : G, rationalTensor G x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : TensorProduct ℤ ℚ G)
  obtain ⟨n, hn, x, hx⟩ := rationalTensor_denominator v
  refine ⟨x, ?_⟩
  intro h
  rw [h, ← Int.cast_smul_eq_zsmul ℚ] at hx
  exact hv ((smul_eq_zero.mp hx).resolve_left (by exact_mod_cast hn))

attribute [local instance] endTensorModule

/-- One nontorsion point detects every integral endomorphism.
Clearing a denominator extends the evaluation embedding to the rational algebra. -/
theorem finite_by_point {S G : Type*} [Ring S] [AddCommGroup G] [Module S G]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ G)] (x : G)
    (h : ∀ s : S, rationalTensor G (s • x) = 0 → s = 0) :
    FiniteDimensional ℚ (TensorProduct ℤ ℚ S) := by
  let ev : TensorProduct ℤ ℚ S →ₗ[ℚ] TensorProduct ℤ ℚ G :=
    { toFun := fun d => endTensorAction S G d (rationalTensor G x)
      map_add' := by intro d e; rw [map_add]; rfl
      map_smul' := by intro q d; rw [map_smul]; rfl }
  apply FiniteDimensional.of_injective ev
  intro d e he
  obtain ⟨n, hn, s, hs⟩ := rationalTensor_denominator (d-e)
  have hz : s = 0 := by
    apply h
    rw [← endTensor_smul]
    change ev (rationalTensor S s) = 0
    rw [← hs, map_zsmul, map_sub, he, sub_self, smul_zero]
  rw [hz, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hs
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simpa only [inv_smul_smul₀ hn', smul_zero, sub_eq_zero] using
    congrArg (fun z : TensorProduct ℤ ℚ S => (n : ℚ)⁻¹ • z) hs

end Q484.Rank
