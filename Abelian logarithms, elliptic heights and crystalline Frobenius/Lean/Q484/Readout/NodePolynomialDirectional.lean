import Q484.Readout.NodeDerivativePolynomial
namespace Q484.Readout
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section

variable {I F : Type} [Field F] {n : ℕ}
set_option maxHeartbeats 1000000 in
theorem nodePolynomial_directional (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (z : (Fin n → ℂ) → I → ℂ)
    (hd : ∀ (v : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ => z (u • v) j)
        (∑ i, v i * eval (z (t • v)) (MvPolynomial.map σ (D i (X j)))) t)
    (v : Fin n → ℂ) (p : MvPolynomial I F) :
    ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun u : ℂ => eval (z (u • v)) (MvPolynomial.map σ p))
      (∑ i, v i * eval (z (t • v)) (MvPolynomial.map σ (D i p))) t := by
  let f := fun p : MvPolynomial I F => fun w => eval (z w) (MvPolynomial.map σ p)
  have fa (p q : MvPolynomial I F) (a : Fin n → ℂ) :
      f (p + q) a = f p a + f q a :=
    (congrArg (eval (z a)) ((MvPolynomial.map σ).map_add p q)).trans
      ((eval (z a)).map_add _ _)
  have fm (p q : MvPolynomial I F) (a : Fin n → ℂ) :
      f (p * q) a = f p a * f q a :=
    (congrArg (eval (z a)) ((MvPolynomial.map σ).map_mul p q)).trans
      ((eval (z a)).map_mul _ _)
  have fx (j : I) (a : Fin n → ℂ) : f (X j) a = z a j := by
    simp only [f, map_X, eval_X]
  have hdir (v : Fin n → ℂ) (p : MvPolynomial I F) :
      ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun u : ℂ => f p (u • v))
        (∑ i, v i * f (D i p) (t • v)) t := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hc (i : Fin n) : D i (C a) = 0 := (D i).map_algebraMap a
      filter_upwards with t
      simp only [f, hc, map_zero, mul_zero, Finset.sum_const_zero, map_C, eval_C]
      exact hasDerivAt_const _ _
    | add p r hp hr =>
      filter_upwards [hp, hr] with t h₁ h₂
      have hadd (i : Fin n) : D i (p + r) = D i p + D i r := (D i).map_add p r
      simp only [hadd, fa, mul_add, Finset.sum_add_distrib]
      exact h₁.add h₂
    | mul_X p j hp =>
      filter_upwards [hp, hd v j] with t h₁ h₂
      have he : (∑ i, v i * f (D i (p * X j)) (t • v)) =
          (∑ i, v i * f (D i p) (t • v)) * z (t • v) j +
          f p (t • v) * (∑ i, v i * f (D i (X j)) (t • v)) := by
        rw [add_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(D i).leibniz, smul_eq_mul, smul_eq_mul, fa, fm, fm, fx, mul_add]
        congr 1 <;> ac_rfl
      rw [he]
      simp only [fm, fx]
      exact h₁.mul h₂
  exact hdir v p
end
end Q484.Readout


