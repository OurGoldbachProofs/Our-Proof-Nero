import Q473Plus.Lie.BracketLinear
import Q473Plus.Lie.TripleSystem
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

variable {r : ℕ} {σ K : Type} [NormedField K]

def unpack3 (x : Fin (3*r) → K) : Coords (Fin r → K) :=
  (fun i => x (pos3 0 i), fun i => x (pos3 1 i), fun i => x (pos3 2 i))

theorem residual_bound (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    (x : Fin (3*r) → K) (P : Fin (3*r) → Fin (3*r) → K)
    (Q : Fin (3*r) → Fin r → K) (u : Fin 3 → K)
    {c d : ℝ} (hc : 0 ≤ c)
    (h : (bracketTensor b f).equations ev 1 (fun z => ‖z‖ ≤ c ∧ ‖z‖ ≤ d) x P Q u) :
    ‖residual B (unpack3 x)‖ ≤ c := by
  have H (t : Fin 3) (k : Fin r) := (h.1 (pos3 t k)).1
  simp only [residual_row] at H
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hc).mpr ?_,(pi_norm_le_iff_of_nonneg hc).mpr ?_,
    (pi_norm_le_iff_of_nonneg hc).mpr ?_⟩
  · intro k
    simpa [Triple.residual,Triple.quad,unpack3,hb,mate,weight] using H 0 k
  · intro k
    simpa [Triple.residual,Triple.quad,unpack3,hb,mate,weight,show (1:Fin 3)+1 = 2 by decide,
      show (1:Fin 3)+2 = 0 by decide] using H 1 k
  · intro k
    simpa [Triple.residual,Triple.quad,unpack3,hb,mate,weight,show (2:Fin 3)+1 = 0 by decide,
      show (2:Fin 3)+2 = 1 by decide] using H 2 k

end Q473Plus.Lie.Grid

