import Q484.Perimeter.PowerAlphabet
import Q484.Perimeter.AlphabetMono
import Q484.Perimeter.PowerLog

namespace Q484.Perimeter.Scalar
open Real
open scoped Classical

variable {𝕜 : Type} [Field 𝕜] {S : Type} [Fintype S]

theorem diagonal_log_mono (P : OrdinarySystem 𝕜 S) (I : Set S) (hi : I.Nonempty)
    (D E : Type) [Fintype D] [Fintype E] [Nonempty D] (m n : ℕ)
    (h : Fintype.card D ^ m ≤ Fintype.card E ^ n) :
    (m : ℝ) * log (P.value (fun i => i ∈ I → D) (fullDiagonal I D)) ≤
    (n : ℝ) * log (P.value (fun i => i ∈ I → E) (fullDiagonal I E)) := by
  have hc := diagonal_card_mono P I hi (Fin m → D) (Fin n → E)
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using h)
  rw [diagonal_power, diagonal_power] at hc
  have hl := log_le_log (pow_pos (fullDiagonal_positive P I D) m) hc
  rwa [log_pow, log_pow] at hl

theorem diagonal_log (P : OrdinarySystem 𝕜 S) (I : Set S) (hi : I.Nonempty)
    (D : Type) [Fintype D] [Nonempty D] :
    log (P.value (fun i => i ∈ I → D) (fullDiagonal I D)) =
      log (P.value (fun i => i ∈ I → Fin 2) (fullDiagonal I (Fin 2))) *
        (log (Fintype.card D) / log 2) := by
  apply log_of_power_comparison Fintype.card_pos
    (log_nonneg (diagonal_one_le P I (Fin 2))) (log_nonneg (diagonal_one_le P I D))
  · intro m n h
    exact diagonal_log_mono P I hi (Fin 2) D m n (by simpa using h)
  · intro m n h
    exact diagonal_log_mono P I hi D (Fin 2) n m (by simpa using h)

variable {Δ : Set (ℝ × ℝ) → ℝ}

/-- The binary price on any nonempty retained support, including a
singleton. This is the compatibility with adjoining one-dimensional legs. -/
def WholePlane.bits (G : WholePlane 𝕜 Δ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (I : Set S), I.Nonempty →
      Δ (Set.range p) * (log ((G.atSites S p hp ap).value
        (fun i => i ∈ I → Fin 2) (fullDiagonal I (Fin 2))) / log 2) = Δ (p '' I)

theorem WholePlane.diagonals_of_bits (G : WholePlane 𝕜 Δ) (bits : G.bits) :
    G.diagonals := by
  intro S inst dec p hp ap I hi D f n
  rw [diagonal_log _ I hi D, ← bits S p hp ap I hi]
  ring

end Q484.Perimeter.Scalar
