import Q473Plus.Lie.Detector
import Q473Plus.Lie.NormEquations
import Q473Plus.Lie.RowsNewton
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

theorem integral_newton {r : ℕ} {σ S K : Type} [CommRing S]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsUltrametricDist (Coords (Fin r → K))]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* S)
    (i : S →+* K) (ball : ∀ z, ‖i z‖ ≤ 1) (π : S) (s : ℕ) (hs : 0 < s)
    (hp : i π ≠ 0) (hlt : ‖i π‖ < 1)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ a, ∑ j, i (ev (poly id (b k a j))) * v a * w j)
    (bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    (skew : ∀ x y, B x y = - B y x) (alt : ∀ x, B x x = 0)
    (cont : Continuous (Triple.residual B))
    (φ : (Fin r → K) →ₗ[K] K) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖)
    (hf : ∀ z, φ z = ∑ a, i (ev (poly id (f a))) * z a)
    (h : ∃ x P Q u, (bracketTensor b f).equations ev (π^s)
      (fun z => π^(12*s) ∣ z) x P Q u) :
    ∃ t, ∃ y : Coords (Fin r → K), ‖y‖ ≤ (‖i π‖^s)⁻¹ ∧ ‖i π‖^s ≤ ‖detectors φ t y‖ ∧
      B y.1 y.2.1 = y.2.2 ∧ B y.2.2 y.1 = (2 : K) • y.1 ∧ B y.2.1 y.2.2 = (2 : K) • y.2.1 := by
  obtain ⟨x,P,Q,u,h⟩ := h
  have he := (bracketTensor b f).norm_equations ev i ball π s hp hlt x P Q u h
  have pos := norm_pos_iff.mpr hp
  have small (z : S) : ‖i z / i (π^s)‖ ≤ (‖i π‖^s)⁻¹ := by
    rw [norm_div,map_pow,norm_pow,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (ball z)
  have e : ‖i (π^s)‖ = ‖i π‖^s := by rw [map_pow,norm_pow]
  dsimp only at he
  rw [e] at he
  refine rows_newton b f (i.comp ev) B hb bound jac skew alt cont
    (fun j => i (x j) / i (π^s)) (Matrix.of fun k j => i (P k j) / i (π^s))
    (Matrix.of fun k j => i (Q k j) / i (π^s)) (fun j => i (u j) / i (π^s))
    (pow_pos pos s) (pow_lt_one₀ pos.le hlt hs.ne') (fun j => small _)
    (fun k j => small _) (fun k j => small _) (fun j => small _) he
    (detectors φ) (detectors_bound φ hφ) ?_
  intro t
  change φ (component t (unpack3 _)) = _
  rw [hf]
  simp only [component_unpack,RingHom.comp_apply]

end Q473Plus.Lie.Grid
