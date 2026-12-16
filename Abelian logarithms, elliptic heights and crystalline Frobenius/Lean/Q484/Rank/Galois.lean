import Mathlib

namespace Q484.Rank

open Submodule

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

def conjugateSpan (V : Submodule K (ι → K)) : Submodule K (ι → K) :=
  span K {x | ∃ (σ : K ≃ₐ[ℚ] K) (v : ι → K), v ∈ V ∧ x = σ ∘ v}

theorem rational_annihilator_iff (V : Submodule K (ι → K)) (a : ι → ℚ) :
    (∀ x ∈ conjugateSpan V, ∑ i, algebraMap ℚ K (a i) * x i = 0) ↔
      (∀ x ∈ V, ∑ i, algebraMap ℚ K (a i) * x i = 0) := by
  constructor
  · intro h x hx
    apply h
    unfold conjugateSpan
    apply subset_span
    exact ⟨1, x, hx, rfl⟩
  intro h x hx
  unfold conjugateSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, v, hv, rfl⟩ := hx
    simpa only [map_sum, map_mul, AlgEquiv.commutes, map_zero, Function.comp_apply]
      using congrArg σ (h v hv)
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (algebraMap ℚ K _) c,
      ← Finset.mul_sum, hx, mul_zero]

theorem conjugateSpan_stable (V : Submodule K (ι → K)) (τ : K ≃ₐ[ℚ] K)
    (x : ι → K) (hx : x ∈ conjugateSpan V) : τ ∘ x ∈ conjugateSpan V := by
  unfold conjugateSpan at *
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, v, hv, rfl⟩ := hx
    exact subset_span ⟨σ.trans τ, v, hv, rfl⟩
  | zero =>
    rw [show τ ∘ (0 : ι → K) = 0 by ext; simp]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show τ ∘ (x + y) = τ ∘ x + τ ∘ y by ext; simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show τ ∘ (c • x) = τ c • (τ ∘ x) by ext; simp]
    exact Submodule.smul_mem _ _ hx

-- §10, lines 4095–4099. Finite Galois descent by averaging a normalized
-- vector and eliminating one coordinate. The fixed-field premise is the
-- fixed-field theorem for the finite Galois coefficient field.
theorem stable_space_descent [Fintype (K ≃ₐ[ℚ] K)]
    (fixed : ∀ z : K, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ q : ℚ, algebraMap ℚ K q = z)
    (V : Submodule K (ι → K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) (v : ι → K), v ∈ V → σ ∘ v ∈ V) :
    V = span K {v | v ∈ V ∧ ∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q} := by
  classical
  refine le_antisymm ?_ (span_le.mpr fun _ h => h.1)
  let W := span K {v | v ∈ V ∧ ∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q}
  suffices aux : ∀ s : Finset ι, ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ W by
    exact fun v hv => aux Finset.univ v hv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ h
    rw [show v = 0 by ext i; exact h i (by simp)]
    exact W.zero_mem
  | @insert i s hi ih =>
    intro v hv hs
    by_cases hz : v i = 0
    · apply ih v hv
      intro j hj
      by_cases he : j = i
      · rw [he, hz]
      exact hs j (by simp [he, hj])
    let u := (v i)⁻¹ • v
    let t : ι → K := ∑ σ : K ≃ₐ[ℚ] K, σ ∘ u
    have ht : t ∈ V := Submodule.sum_mem V fun σ _ => stable σ u (V.smul_mem _ hv)
    have te (j : ι) : t j = ∑ σ : K ≃ₐ[ℚ] K, σ (u j) := by
      simp [t, Finset.sum_apply]
    have tf (j : ι) (τ : K ≃ₐ[ℚ] K) : τ (t j) = t j := by
      rw [te, map_sum]
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : K ≃ₐ[ℚ] K => σ (u j))
    choose q hq using fun j => fixed (t j) (tf j)
    have tw : t ∈ W := subset_span ⟨ht, q, funext fun j => (hq j).symm⟩
    have ti : t i ≠ 0 := by
      rw [te]
      simp [u, hz, Fintype.card_ne_zero]
    have hw : v - (v i / t i) • t ∈ W := by
      apply ih _ (V.sub_mem hv (V.smul_mem _ ht))
      intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : j = i
      · rw [he, div_mul_cancel₀ _ ti, sub_self]
      have h := hs j (by simp [he, hj])
      simp [te, u, h]
    simpa only [sub_add_cancel] using W.add_mem hw (W.smul_mem (v i / t i) tw)

end Q484.Rank
