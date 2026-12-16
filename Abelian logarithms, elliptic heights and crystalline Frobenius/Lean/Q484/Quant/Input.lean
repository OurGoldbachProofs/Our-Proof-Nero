import Q484.Quant.JetSequence
import Q484.Quant.Prepare

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Tensor MvPolynomial Asymptotics

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]

structure QuantitativeInput (r u : ℕ) (E : ℝ) (z : ι → K) where
  θ : ℝ
  ε : ℝ
  ht : 0 < θ
  ht' : θ < 1
  he : 0 < ε
  gap : ((1 + θ) * ((Fintype.card ι * r : ℕ) : ℝ) + ε) ^ (u - 1) *
    ((u - 1).factorial : ℝ) < E
  f : ℕ → MvPolynomial ι ℤ
  hH : Tendsto (fun n => coeffHeight (f n)) atTop atTop
  hf : ∀ n, f n ≠ 0 ∧ (f n).totalDegree ≤ r
  anchors : Finset (ι → ℤ)
  a : ℕ → ι → ℤ
  ha : ∀ n, a n ∈ anchors
  hne : ∀ n, eval (a n) (f n) ≠ 0
  D : ℕ
  hD : 0 < D
  B : ℝ
  hB : 0 ≤ B
  c : ℕ → (Fin (Fintype.card ι * r) → Letter ι) → ℤ
  bound : ∀ n, ‖(integralForm ℂ (c n)).toContinuousLinearMap‖ ≤ B * coeffHeight (f n)
  read : ∀ n (M : Type) [NontriviallyNormedField M] [CharZero M] [CompleteSpace M]
      (τ : M) (U : Matrix ι ι M) (x : ι → M),
      integralForm M (c n) (pureCoordinates _ (periodVector τ U x)) =
        (D : M) * U.det ^ r * aeval x (MvPolynomial.map (algebraMap ℤ ℚ) (f n))
  jets : ∀ P : ℕ → ℝ, Tendsto P atTop atTop →
    (fun n => Real.log (P n)) =O[atTop]
      (fun n => Real.log (coeffHeight (f n)) ^
        (((1 + θ) * ((Fintype.card ι * r : ℕ) : ℝ) + ε) ^ (u - 1) *
          ((u - 1).factorial : ℝ))) →
    ∀ᶠ n in atTop, ∀ w : Fin (Fintype.card ι * r) → Letter ι,
      localPair 1 ((2 : ℝ) ^ (-30 * P n)) (pureCoordinates _ (jetDirection ι K) w)
        (aeval z (jetTensor _ (fun i => (a n i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (algebraMap ℤ ℚ) (f n)) w))

theorem failure_input (r u : ℕ) (E : ℝ) (z : ι → K)
    (hk : 0 < ((Fintype.card ι * r : ℕ) : ℝ))
    (he : ((Fintype.card ι * r : ℕ) : ℝ) ^ (u - 1) * ((u - 1).factorial : ℝ) < E)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : K)‖ = (padicNorm p (x : ℚ) : ℝ))
    (qual : ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
      aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) ≠ 0)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial ι ℤ,
      f ≠ 0 → f.totalDegree ≤ r → ∀ H : ℝ, 2 ≤ H →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      -Real.log ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ E)) :
    Nonempty (QuantitativeInput r u E z) := by
  obtain ⟨θ,ε,f,ht,ht',hg,hgap,hH,hf,hsmall⟩ :=
    failure_precision r u hk he (fun f => ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)‖)
      (fun f hne hd => norm_pos_iff.mpr (qual f hne hd)) h
  obtain ⟨S,D,B,hD,hB,hprep⟩ := prepare_readout ι r
  choose a ha hne hb hrep using fun n => hprep (f n) (hf n).1 (hf n).2
  choose c hbound hread using hrep
  exact ⟨⟨θ,ε,ht,ht',hg,hgap,f,hH,hf,S,a,ha,hne,D,hD,B,hB,c,hbound,hread,
    jet_sequence _ S z ultra p hp hnorm f a ha hne hb hH hsmall⟩⟩

end Q484.Quant
