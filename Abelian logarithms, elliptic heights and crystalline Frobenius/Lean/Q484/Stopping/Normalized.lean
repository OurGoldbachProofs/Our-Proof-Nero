import Q484.Stopping.Space
import Q484.Stopping.PrimeSeparation

namespace Q484.Stopping
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def integerForm (f : κ → ℤ) : (κ → ℤ) →ₗ[ℤ] ℤ :=
  ∑ i, f i • LinearMap.proj i

theorem integerForm_apply (f v : κ → ℤ) : integerForm f v = ∑ i, f i * v i := by
  simp [integerForm, LinearMap.sum_apply]

theorem integerForm_single (f : κ → ℤ) (i : κ) : integerForm f (Pi.single i 1) = f i := by
  simp [integerForm_apply, Pi.single_apply, mul_ite]

theorem integerForm_ext (D : (κ → ℤ) →ₗ[ℤ] ℤ) (v : κ → ℤ) :
    ∑ i, D (Pi.single i 1) * v i = D v := by
  have hv : ∑ i, v i • (Pi.single i 1 : κ → ℤ) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

noncomputable def normalizedEval (e : κ) (h : κ → ℂ) :
    ((κ → ℤ) →ₗ[ℤ] ℤ) →ₗ[ℤ] ℂ where
  toFun D := integralForm ℂ (fun i => D (Pi.single i 1)) h / h e
  map_add' D F := by
    simp [integralForm_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c D := by
    simp [integralForm_apply, zsmul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

theorem normalizedEval_proj (e : κ) (h : κ → ℂ) (he : h e ≠ 0) :
    normalizedEval e h (LinearMap.proj e) = 1 := by
  simp [normalizedEval, integralForm_apply, Pi.single_apply, ite_mul, he]

theorem normalizedEval_form (e : κ) (h : κ → ℂ) (f : κ → ℤ) :
    normalizedEval e h (integerForm f) = integralForm ℂ f h / h e := by
  change integralForm ℂ (fun i => integerForm f (Pi.single i 1)) h / h e = _
  simp only [integerForm_single]

theorem normalized_stop (e : κ) (h : κ → ℂ) (L H : ℤ) (δ ε : ℝ)
    (he : h e ≠ 0) (hL : L ≤ H) (hδ : δ * ‖h e‖ ≤ ε)
    (W : Submodule ℤ (κ → ℤ))
    (hs : ∀ f : κ → ℤ, (∀ i, |f i| ≤ H) → ‖integralForm ℂ f h‖ < ε →
      ∀ v ∈ W, ∑ i, f i * v i = 0)
    (D : (κ → ℤ) →ₗ[ℤ] ℤ) (hb : ∀ i, |D (Pi.single i 1)| < L)
    (hd : ‖normalizedEval e h D‖ < δ) : ∀ v ∈ W, D v = 0 := by
  change ‖integralForm ℂ (fun i => D (Pi.single i 1)) h / h e‖ < δ at hd
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr he)] at hd
  intro v hv
  rw [← integerForm_ext D v]
  exact hs _ (fun i => (hb i).le.trans hL) (hd.trans_le hδ) v hv

end Q484.Stopping
