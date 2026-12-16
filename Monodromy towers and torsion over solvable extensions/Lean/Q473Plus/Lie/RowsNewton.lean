import Q473Plus.Lie.SplitNorm
import Q473Plus.Lie.DetectRows
import Q473Plus.Lie.TripleLift
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

theorem rows_newton {r : ℕ} {σ K : Type} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsUltrametricDist (Coords (Fin r → K))]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    (bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    (skew : ∀ x y, B x y = - B y x) (alt : ∀ x, B x x = 0)
    (cont : Continuous (Triple.residual B))
    (x : Fin (3*r) → K)
    (P : Matrix (Fin (3*r)) (Fin (3*r)) K) (Q : Matrix (Fin (3*r)) (Fin r) K)
    (u : Fin 3 → K) {ρ : ℝ} (hr : 0 < ρ) (hlt : ρ < 1)
    (hx : ∀ i, ‖x i‖ ≤ ρ⁻¹) (hp : ∀ i j, ‖P i j‖ ≤ ρ⁻¹)
    (hq : ∀ i j, ‖Q i j‖ ≤ ρ⁻¹) (hu : ∀ i, ‖u i‖ ≤ ρ⁻¹)
    (h : (bracketTensor b f).equations ev 1 (fun z => ‖z‖ ≤ ρ^10 ∧ ‖z‖ ≤ ρ^4) x P Q u)
    (φ : Fin 3 → Coords (Fin r → K) →+ K)
    (hφ : ∀ t z, ‖φ t z‖ ≤ ‖z‖)
    (evalφ : ∀ t, φ t (unpack3 x) = ∑ i, ev (poly id (f i)) * x (pos3 t i)) :
    ∃ t, ∃ y : Coords (Fin r → K), ‖y‖ ≤ ρ⁻¹ ∧ ρ ≤ ‖φ t y‖ ∧ B y.1 y.2.1 = y.2.2 ∧
      B y.2.2 y.1 = (2 : K) • y.1 ∧ B y.2.1 y.2.2 = (2 : K) • y.2.1 := by
  obtain ⟨t,ht⟩ := detect_rows hr hlt hu h
  refine ⟨t,Triple.lift B bound jac skew alt cont (recoverP P).toAddMonoidHom
    (recoverQ Q).toAddMonoidHom (unpack3 x) (φ t) (hφ t) hr hlt ?_ ?_
    (residual_bound b f ev B hb x P Q u (by positivity) h) ?_ ?_
    (split_norm b f ev B x P Q hb (by positivity) h)⟩
  · rw [norm_unpack3]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ρ⁻¹)).mpr hx
  · rwa [evalφ]
  · intro z
    change ‖unpack3 (P.mulVec (pack3 z))‖ ≤ _
    rw [norm_unpack3]
    exact (mulVec_bound P (pack3 z) (by positivity) hp).trans (by rw [norm_pack3])
  · intro z
    change ‖unpack3 (Q.mulVec z)‖ ≤ _
    rw [norm_unpack3]
    exact mulVec_bound Q z (by positivity) hq

end Q473Plus.Lie.Grid
