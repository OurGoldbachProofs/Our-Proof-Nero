import Mathlib

namespace Q484.Division

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  {G : Type} [AddCommGroup G] [DistribMulAction (Ω ≃ₐ[K] Ω) G]

/-- The subgroup fixing the three sets of generators at the division level of §2. -/
def divStabilizer (N : ℕ) (Q : G) : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {σ | (∀ x : G, N • x = 0 → σ • x = x) ∧
    σ • Q = Q ∧ ∀ z : Ω, z ^ N = 1 → σ z = z}
  one_mem' := ⟨fun x _ => one_smul _ x, one_smul _ Q, fun _ _ => rfl⟩
  mul_mem' := by
    intro σ τ h k
    refine ⟨fun x hx => ?_, ?_, fun z hz => ?_⟩
    · rw [mul_smul, k.1 x hx, h.1 x hx]
    · rw [mul_smul, k.2.1, h.2.1]
    · change σ (τ z) = z
      rw [k.2.2 z hz, h.2.2 z hz]
  inv_mem' := by
    intro σ h
    refine ⟨fun x hx => ?_, ?_, fun z hz => ?_⟩
    · exact (inv_smul_eq_iff.mpr (h.1 x hx).symm)
    · exact (inv_smul_eq_iff.mpr h.2.1.symm)
    · change σ.symm z = z
      exact σ.symm_apply_eq.mpr (h.2.2 z hz).symm

variable {K Ω} {N M : ℕ} {Q R : G} {σ : Ω ≃ₐ[K] Ω}

theorem mem_divStabilizer : σ ∈ divStabilizer K Ω N Q ↔
    (∀ x : G, N • x = 0 → σ • x = x) ∧
    σ • Q = Q ∧ ∀ z : Ω, z ^ N = 1 → σ z = z := Iff.rfl

theorem divStabilizer_fiber (h : σ ∈ divStabilizer K Ω N Q)
    (he : N • R = N • Q) : σ • R = R := by
  have hd := (mem_divStabilizer.mp h).1 (R - Q) (by rw [smul_sub, he, sub_self])
  rw [smul_sub, (mem_divStabilizer.mp h).2.1] at hd
  exact sub_left_inj.mp hd

theorem divStabilizer_normal (hinv : ∀ τ : Ω ≃ₐ[K] Ω, τ • (N • Q) = N • Q) :
    (divStabilizer K Ω N Q).Normal := by
  constructor
  intro σ h τ
  have hs := mem_divStabilizer.mp h
  refine mem_divStabilizer.mpr ⟨fun x hx => ?_, ?_, fun z hz => ?_⟩
  · have ht : N • (τ⁻¹ • x) = 0 := by
      rw [smul_comm N τ⁻¹, hx, smul_zero]
    rw [mul_smul, mul_smul, hs.1 _ ht, smul_inv_smul]
  · have ht : N • (τ⁻¹ • Q) = N • Q := by
      rw [smul_comm N τ⁻¹, hinv]
    rw [mul_smul, mul_smul, divStabilizer_fiber h ht, smul_inv_smul]
  · change τ (σ (τ.symm z)) = z
    have ht : (τ.symm z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    rw [hs.2.2 _ ht, AlgEquiv.apply_symm_apply]

theorem divStabilizer_anti (h : M ∣ N)
    (hQ : ∀ τ : Ω ≃ₐ[K] Ω, τ • Q = Q → τ • R = R) :
    divStabilizer K Ω N Q ≤ divStabilizer K Ω M R := by
  obtain ⟨d, rfl⟩ := h
  intro τ ht
  have hs := mem_divStabilizer.mp ht
  refine mem_divStabilizer.mpr ⟨fun x hx => hs.1 x ?_, hQ τ hs.2.1,
    fun z hz => hs.2.2 z ?_⟩
  · rw [Nat.mul_comm, mul_smul, hx, smul_zero]
  · rw [pow_mul, hz, one_pow]

end Q484.Division
