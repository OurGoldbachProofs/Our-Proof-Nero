import Q484.OneEquation.NodePower

namespace Q484.CompareFull
open Filter MvPolynomial
open scoped Classical

private theorem modelEvalInt {L K Vars : Type} [Field L] [Field K] [Algebra L K]
    (ψ : K →+* ℂ) (grid : Vars → ℤ) (f : MvPolynomial Vars L) :
    ψ (eval (fun x => (grid x : K)) (MvPolynomial.map (algebraMap L K) f)) =
      eval₂Hom (ψ.comp (algebraMap L K)) (fun x => (grid x : ℂ)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval_X,eval₂Hom_X',map_intCast,hf]

theorem modelTensorBound {L Vars I : Type} [Field L] [NumberField L] [Fintype Vars]
    [Fintype I] (tensor : I → MvPolynomial Vars L) (B : ℕ) :
    ∃ a : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {K : Type} [Field K] [Algebra L K]
      (grid : Vars → ℤ), (∀ x, (grid x).natAbs ≤ m^B) →
      ∀ (ψ : K →+* ℂ) j, ‖ψ (eval (fun x => (grid x:K))
        (MvPolynomial.map (algebraMap L K) (tensor j)))‖ ≤ (m:ℝ)^a := by
  choose e he using fun p : (L →+* ℂ) × I => OneEquation.polynomialBound (tensor p.2) p.1 B
  refine ⟨Finset.univ.sup e, ?_⟩
  filter_upwards [eventually_all.mpr he, eventually_ge_atTop 1] with m hm hm₁
  intro K _ _ grid hg ψ j
  rw [modelEvalInt]
  have hz : ‖fun x => (grid x:ℂ)‖ ≤ (m:ℝ)^B := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hg x
  exact (hm (ψ.comp (algebraMap L K),j) _ hz).trans
    (pow_le_pow_right₀ (by exact_mod_cast hm₁) (Finset.le_sup (f := e) (Finset.mem_univ _)))

end Q484.CompareFull
