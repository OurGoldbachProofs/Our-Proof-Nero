import Q484.Rank.Tensor

namespace Q484.Curve
open Q484.Rank Module
open scoped TensorProduct Matrix

variable {F D S : Type*} [Field F] [CharZero F] [DivisionRing D] [Algebra ℚ D]
    [Ring S] (R : (ℚ ⊗[ℤ] S) ≃ₐ[ℚ] D)

theorem integral_end_span :
    Submodule.span F (Set.range fun s : S => (1 : F) ⊗ₜ[ℚ] R (rationalTensor S s)) = ⊤ := by
  let U := Submodule.span F (Set.range fun s : S => (1 : F) ⊗ₜ[ℚ] R (rationalTensor S s))
  apply top_unique
  intro z hz
  clear hz
  change z ∈ U
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact U.add_mem hx hy
  | tmul a d =>
    obtain ⟨m,hm,s,hs⟩ := rationalTensor_denominator (R.symm d)
    have hr : m • d = R (rationalTensor S s) := by rw [← hs,map_zsmul,R.apply_symm_apply]
    have ht : (1 : F) ⊗ₜ[ℚ] R (rationalTensor S s) ∈ U := Submodule.subset_span ⟨s,rfl⟩
    have h : (m : F) • ((1 : F) ⊗ₜ[ℚ] d) ∈ U := by
      rw [Int.cast_smul_eq_zsmul]
      change m • TensorProduct.mk ℚ F D 1 d ∈ U
      rw [← map_zsmul,hr]
      exact ht
    have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
    have h1 := U.smul_mem (m : F)⁻¹ h
    rw [inv_smul_smul₀ hm'] at h1
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using U.smul_mem a h1

set_option maxHeartbeats 1600000 in
theorem all_end_intertwine {V σ : Type*} [AddCommGroup V] [Module F V] [Fintype σ]
    {n : ℕ} (a : σ → ℕ) (T : V ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F))
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (ρ : (F ⊗[ℚ] D) →ₐ[F] Module.End F V)
    (h : ∀ (s : σ) (t : S) (p : Fin (a s)) (x : V),
      let r := (1 : F) ⊗ₜ[ℚ] R (rationalTensor S t)
      (fun v => T (ρ r x) ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x ⟨s,v,p⟩)) :
    ∀ (s : σ) (r : F ⊗[ℚ] D) (p : Fin (a s)) (x : V),
      (fun v => T (ρ r x) ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x ⟨s,v,p⟩) := by
  intro s r p x
  have hr : r ∈ Submodule.span F (Set.range fun t : S =>
      (1 : F) ⊗ₜ[ℚ] R (rationalTensor S t)) := by rw [integral_end_span]; trivial
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨t,rfl⟩ := hr
    exact h s t p x
  | zero => simp; rfl
  | add r t _ _ hr ht =>
    rw [map_add,map_add,Pi.add_apply,Matrix.add_mulVec,← hr,← ht]
    ext v
    simp
  | smul c r _ hr =>
    rw [map_smul,map_smul,Pi.smul_apply,Matrix.smul_mulVec,← hr]
    ext v
    simp

end Q484.Curve


