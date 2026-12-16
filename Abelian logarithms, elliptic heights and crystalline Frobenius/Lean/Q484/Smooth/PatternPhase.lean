import Q484.Compression.PhaseSub
import Q484.Compression.ExpandMatrix
namespace Q484.Smooth
open Q484.Compression MvPolynomial
noncomputable section
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] {d : ℕ}
    (S : Finset (Finset ι)) (j : ι → Fin d) (z : ι → Fin d → ℂ)

def facePattern (c : ↥S) (r : ι) : Option (Fin d) :=
  if r ∈ c.val then some (j r) else none

theorem facePattern_prod (x : ι → ℂ) (hz : ∀ r, z r (j r) = x r) (c : ↥S) :
    (∏ r, ((facePattern S j c r).map (z r)).getD 1) = ∏ r ∈ c.val, x r := by
  calc
    _ = ∏ r, if r ∈ c.val then x r else 1 := by
      apply Finset.prod_congr rfl
      intro r _
      by_cases hr : r ∈ c.val <;> simp [facePattern, hr, hz]
    _ = _ := by rw [← Finset.prod_filter]; simp

def faceSymbol (q₀ : ↥S → ℂ × (τ → ℂ)) (scale : ℂ) :=
  scale • (∑ c : ↥S, (∏ r, ((facePattern S j c r).map (z r)).getD 1) • q₀ c)

theorem faceSymbol_coeff (q₀ : ↥S → ℂ × (τ → ℂ)) (scale : ℂ)
    (x : ι → ℂ) (hz : ∀ r, z r (j r) = x r) (t : τ) :
    (faceSymbol S j z q₀ scale).2 t = scale * ∑ c : ↥S, (∏ r ∈ c.val, x r) * (q₀ c).2 t := by
  simp only [faceSymbol, Prod.smul_snd, Prod.snd_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, facePattern_prod S j z x hz]

theorem faceSymbol_phase (q₀ : ↥S → ℂ × (τ → ℂ)) (scale : ℂ)
    (ρ Δ : ι → ℂ) (hz : ∀ r, z r (j r) = (ρ + Δ) r) :
    (∑ t, C ((faceSymbol S j z q₀ scale).2 t) * X t) =
      C scale * phase S (rowForm (Matrix.of fun c t => (q₀ c).2 t)) (ρ + Δ) := by
  simp only [faceSymbol_coeff S j z q₀ scale _ hz, phase, rowForm, Matrix.of_apply,
    map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem faceSymbol_expanded {U : Type*} [Fintype U] (full : Finset ↥S)
    (H : Matrix ↥full U ℂ) (scalar : ↥S → ℂ) (scale : ℂ)
    (ρ Δ : ι → ℂ) (hz : ∀ r, z r (j r) = (ρ + Δ) r) :
    (∑ t, C ((faceSymbol S j z (fun c => (scalar c, expandMatrix full H c)) scale).2 t) * X t) =
      C scale * phase S (rowForm (expandMatrix full H)) (ρ + Δ) :=
  faceSymbol_phase S j z (fun c => (scalar c, expandMatrix full H c)) scale ρ Δ hz
end
end Q484.Smooth
