import Q484.Readout.NodePolynomialDirectional
namespace Q484.Readout
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section

variable {I F : Type} [Field F] {n : ℕ}
set_option maxHeartbeats 320000 in
theorem nodeDerivativePolynomial_eval (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (x : I → ℂ) (q : MvPolynomial I F) (k : Fin n → ℕ) :
    algebraicJet (fun i => D i) (fun p => eval x (MvPolynomial.map σ p)) q k =
      eval x (MvPolynomial.map σ (nodeDerivativePolynomial D q k)) := by
  let e := (eval x).comp (MvPolynomial.map σ)
  change algebraicJet (fun i => D i) e q k = e (nodeDerivativePolynomial D q k)
  unfold algebraicJet nodeDerivativePolynomial wordCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · dsimp only
    rw [e.map_mul, div_eq_mul_inv, mul_comm]
    have ec (r : F) : e (C r) = σ r := by
      change eval x (MvPolynomial.map σ (C r)) = _
      rw [map_C, eval_C]
    rw [ec, map_inv₀, map_natCast]
  · exact e.map_zero.symm

set_option maxHeartbeats 320000 in
theorem nodeDerivativeFamily (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (z : (Fin n → ℂ) → I → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun w => z w j) 0)
    (hd : ∀ (v : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ => z (u • v) j)
        (∑ i, v i * eval (z (t • v)) (MvPolynomial.map σ (D i (X j)))) t)
    (q : MvPolynomial I F) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (z 0) (MvPolynomial.map σ (nodeDerivativePolynomial D q k)) *
        ∏ i, w i ^ k i) (eval (z w) (MvPolynomial.map σ q)) := by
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
  have han (p : MvPolynomial I F) : AnalyticAt ℂ (f p) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [f, map_C, eval_C]; exact analyticAt_const
    | add p r hp hr =>
      rw [show f (p + r) = f p + f r from funext (fa p r)]
      exact hp.add hr
    | mul_X p j hp =>
      rw [show f (p * X j) = f p * (fun a => z a j) from
        funext fun a => (fm p (X j) a).trans (congrArg (f p a * ·) (fx j a))]
      exact hp.mul (ha j)
  obtain ⟨r,hr,hs⟩ := algebraicJet_series (RingHom.id ℂ) (fun i => D i)
    (fun p => f p 0) f (fun _ => rfl) (nodePolynomial_directional σ D z hd) q (han q)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with w hw
  refine (hs w (by simpa [Metric.mem_ball] using hw)).congr_fun ?_
  intro k
  apply congrArg (fun c => c * ∏ i, w i ^ k i)
  exact (nodeDerivativePolynomial_eval σ D (z 0) q k).symm
end
end Q484.Readout

