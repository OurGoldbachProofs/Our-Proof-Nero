import Q473Plus.Lie.IntegralNewton
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

theorem effective_triple {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    {r : ℕ} (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (a : Formula ℤ σ) (F : List (Formula ℤ σ))
    (h : (bracketTensor b f).generic a F)
    {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℤ_[p] E]
    [FaithfulSMul ℤ_[p] E] [Algebra ℚ_[p] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E]
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t : ℕ)
    (ha : ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id a))
    (hF : ∀ z ∈ F, ev (poly id z) = 0)
    {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsUltrametricDist (Coords (Fin r → K))]
    (i : integralClosure ℤ_[p] E →+* K) (ball : ∀ z, ‖i z‖ ≤ 1)
    (hp : (p : K) ≠ 0) (hlt : ‖(p : K)‖ < 1)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ j, ∑ l,
      i (algebraMap ℤ_[p] (integralClosure ℤ_[p] E) (ev (poly id (b k j l)))) * v j * w l)
    (bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    (skew : ∀ x y, B x y = - B y x) (alt : ∀ x, B x x = 0)
    (cont : Continuous (Triple.residual B))
    (φ : (Fin r → K) →ₗ[K] K) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖)
    (hf : ∀ z, φ z = ∑ j, i (algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
      (ev (poly id (f j)))) * z j) :
    ∃ s, 1 ≤ s ∧ s ≤ (bracketTensor b f).bound a F h * (t+1) ∧
      ∃ j, ∃ y : Coords (Fin r → K), ‖y‖ ≤ (‖(p : K)‖^s)⁻¹ ∧
        ‖(p : K)‖^s ≤ ‖detectors φ j y‖ ∧ B y.1 y.2.1 = y.2.2 ∧
        B y.2.2 y.1 = (2 : K) • y.1 ∧ B y.2.1 y.2.2 = (2 : K) • y.2.1 := by
  obtain ⟨s,hs,hs',hw⟩ := (bracketTensor b f).solve (E := E) a F h ev t ha
    (fun z hz => by rw [hF z hz]; exact dvd_zero _)
  let j := algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
  have e : i (j p) = p := by rw [map_natCast,map_natCast]
  refine ⟨s,hs,hs',?_⟩
  have H := integral_newton b f (j.comp ev) i ball (j p) s hs (by rwa [e])
    (by rwa [e]) B hb bound jac skew alt cont φ hφ hf hw
  rw [e] at H
  exact H

end Q473Plus.Lie.Grid
