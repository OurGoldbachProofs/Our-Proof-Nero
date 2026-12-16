import Q484.FourierCut.Error
import Q484.FourierCut.PolyBall

namespace Q484.FourierCut

open UnitAddTorus Q484.Arch MvPolynomial

/-- Uniform holomorphic control of the generators in label coordinates. -/
def generatorBalls {σ : Type*} {d : ℕ}
    (z : (Fin d → ℂ) → σ → ℂ) (Ω : Set (Fin d → ℝ)) (η ρ W : ℝ) : Prop :=
  ∀ x, η < Metric.infDist x Ωᶜ →
    (∀ i, AnalyticOnNhd ℂ (fun y => z y i) (Metric.closedBall (fun j => (x j : ℂ)) ρ)) ∧
    ∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ∀ i, ‖z y i‖ ≤ W

noncomputable def conjugatePolynomial {F σ : Type*} [Field F] {d : ℕ}
    (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
    (y : Fin d → ℂ) : ℂ :=
  eval (z y) (MvPolynomial.map τ p)

/-- Explicit finite Fourier polynomial on the whole retained chart.
The coefficients come from a single continuous torus function. -/
def retainedJets {d : ℕ} (Ω : Set (Fin d → ℝ)) (η : ℝ)
    (L H q J : ℕ) (v : Fin d → Fin d → ℂ) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∃ g : C(UnitAddTorus (Fin d), ℂ),
    (∀ u, ‖mFourierCoeff g u‖ ≤ (2 : ℝ) ^ H) ∧
    ∀ x, 3 * η ≤ Metric.infDist x Ωᶜ → ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      ‖holoMultiDeriv v k f (fun j => (x j : ℂ)) / (∏ i, ((k i).factorial : ℂ)) -
        (∑ u ∈ retainedModes d L, mFourierCoeff g u * realPhase x u *
          ∏ i, complexSymbol v axisFrequency u i ^ k i / ((k i).factorial : ℂ))‖ ≤
        (1 / 2 : ℝ) ^ q

theorem polynomial_thickening {F σ : Type*} [Field F] {d D H : ℕ}
    {Ω : Set (Fin d → ℝ)} {η ρ W : ℝ}
    (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ W) (hz : generatorBalls z Ω η ρ W)
    (hm : (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ D ≤ (2 : ℝ) ^ H) :
    ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ (conjugatePolynomial τ p z) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      (∀ y ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖conjugatePolynomial τ p z y‖ ≤ (2 : ℝ) ^ H) ∧
      (fun y : Fin d → ℝ => conjugatePolynomial τ p z (fun j => (y j : ℂ))) =ᶠ[nhds x]
        (fun y => conjugatePolynomial τ p z (fun j => (y j : ℂ))) := by
  intro x hx
  obtain ⟨ha, hb⟩ := polyBall τ p z hD hW (hz x hx).1 (hz x hx).2
  exact ⟨ha, fun y hy => (hb y hy).trans hm, Filter.EventuallyEq.rfl⟩

theorem polynomial_truncation {F σ : Type*} [Field F] {d D L H q J B : ℕ}
    {K η ρ δ W : ℝ} {Ω : Set (Fin d → ℝ)}
    (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
    (hD : p.totalDegree ≤ D) (hW : 1 ≤ W) (hz : generatorBalls z Ω η ρ W)
    (hm : (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ D ≤ (2 : ℝ) ^ H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < L) (ha : 1 ≤ K) (hcut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hB : B ≤ q) (hd : J + d < q)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) :
    retainedJets Ω η L H q J v (conjugatePolynomial τ p z) :=
  chart_retained_error hη hρ hδ hu (fun _ => conjugatePolynomial τ p z)
    (polynomial_thickening τ p z hD hW hz hm) hl ha hcut cost hB hd v hK hdir

end Q484.FourierCut
