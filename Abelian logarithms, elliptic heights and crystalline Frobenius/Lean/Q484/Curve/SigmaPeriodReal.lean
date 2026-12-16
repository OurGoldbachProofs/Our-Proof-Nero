import Q484.Curve.SigmaPeriodBasis

namespace Q484.Curve
open Module
open scoped TensorProduct ComplexConjugate
set_option maxHeartbeats 1600000

theorem sigmaPeriodRealBasis {d : ℕ} (b : Basis (Fin (2*d)) ℝ (Fin d → ℂ)) :
    ∃ h : Basis (Fin (2*d)) ℂ ((Fin d → ℂ) × (Fin d → ℂ)),
      ∀ i, h i = (b i,fun j => conj (b i j)) := by
  classical
  let v := fun i => (b i,fun j => conj (b i j))
  let U := Submodule.span ℂ (Set.range v)
  have graph (x : Fin d → ℂ) : (x, fun j => conj (x j)) ∈ U := by
    have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero =>
      simp only [Pi.zero_apply,map_zero]
      exact U.zero_mem
    | add x y _ _ hx hy =>
      have h : (x+y,fun j => conj ((x+y) j)) =
          (x,fun j => conj (x j)) + (y,fun j => conj (y j)) := by
        apply Prod.ext
        · rfl
        · funext j; simp
      rw [h]
      exact U.add_mem hx hy
    | smul r x _ hx =>
      have h : (r • x,fun j => conj ((r • x) j)) =
          (r : ℂ) • (x,fun j => conj (x j)) := by
        apply Prod.ext <;> funext j <;> simp [Complex.real_smul]
      rw [h]
      exact U.smul_mem _ hx
  have negGraph (x : Fin d → ℂ) : (x, fun j => -conj (x j)) ∈ U := by
    have h := U.smul_mem Complex.I⁻¹ (graph (Complex.I • x))
    have eq : Complex.I⁻¹ • (Complex.I • x,fun j => conj ((Complex.I • x) j)) =
        (x,fun j => -conj (x j)) := by
      apply Prod.ext
      · exact inv_smul_smul₀ Complex.I_ne_zero x
      · funext j
        simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_I,
          neg_mul,mul_neg,inv_mul_cancel_left₀ Complex.I_ne_zero]
    rwa [eq] at h
  have top : ⊤ ≤ U := by
    rintro ⟨x,y⟩ _
    have hx := U.smul_mem (2 : ℂ)⁻¹ (U.add_mem (graph x) (negGraph x))
    have hy := U.smul_mem (2 : ℂ)⁻¹ (U.sub_mem (graph (fun j => conj (y j)))
      (negGraph (fun j => conj (y j))))
    convert U.add_mem hx hy using 1
    apply Prod.ext <;> funext j <;> simp <;> ring
  have li : LinearIndependent ℂ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank top (by
      rw [Module.finrank_prod,Module.finrank_pi]
      simp [two_mul])
  refine ⟨Basis.mk li top,?_⟩
  intro i
  rw [Basis.mk_apply]

theorem sigmaPeriodReal {d : ℕ} (b : Basis (Fin (2*d)) ℝ (Fin d → ℂ)) :
    let M := Submodule.span ℚ (Set.range b)
    ∃ e : (ℂ ⊗[ℚ] ↥M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)),
      ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (M.subtype x, fun i => conj (M.subtype x i)) := by
  obtain ⟨h,hh⟩ := sigmaPeriodRealBasis b
  exact sigmaPeriodBasis b h hh

end Q484.Curve
