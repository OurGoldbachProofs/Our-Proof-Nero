import Q484.Compression.ProductBounds
import Q484.Compression.ChainOutput
import Q484.Smooth.WaveTransfer

namespace Q484.Upper
open Q484.Compression Q484.Smooth

variable {Y Ξ : Type} [Fintype Y] [DecidableEq Y]

private theorem blockProduct (M : Ξ → Matrix Y Y ℂ) {B : ℝ}
    (hb : ∀ j x y, ‖M j x y‖ ≤ B) (l : List Ξ) :
    ∀ x y, ‖(l.map M).prod x y‖ ≤ ((Fintype.card Y : ℝ) * B)^l.length := by
  induction l with
  | nil =>
    intro x y
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split <;> simp
  | cons j l ih =>
    intro x y
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_assoc]
    exact productEntry_norm_le (hb j) ih x y

theorem blockEnvelope {G Λ A K S : Type} [Field K]
    (digit : Λ → List Ξ) (M : G → Ξ → A → Matrix Y Y ℂ)
    (terms : S → List (K × List Λ)) (f : G → K →+* ℂ)
    {n bits : ℕ} {x B : ℝ} (hB : 0 ≤ B)
    (hlen : ∀ l, (digit l).length ≤ n)
    (hb : ∀ g j a i k, ‖M g j a i k‖ ≤ B)
    (ht : ∀ (τ : K →+* ℂ) (d : ℕ) (R : ℝ), 0 ≤ R → ∀ j,
      stationCost d R ((terms j).map fun c => (τ c.1, c.2)) ≤
        ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((d : ℝ) * 2 * R))) :
    let Z := max 1 (((Fintype.card Y : ℝ) * B)^n)
    let T := ((waveIndices x).card : ℝ) *
      ((1 + 2 / (2 : ℝ)^bits) * ((Fintype.card Y : ℝ) * 2 * Z)) * Z
    1 ≤ Z ∧
    (∀ g l a i k, ‖((digit l).map fun j => M g j a).prod i k‖ ≤ Z) ∧
    (∀ g u, stationCost (Fintype.card Y) Z
      ((terms u).map fun c => (f g c.1, c.2)) * Z ≤ T) := by
  intro Z T
  have hz : 1 ≤ Z := le_max_left _ _
  have hz' := zero_le_one.trans hz
  refine ⟨hz, ?_, fun g u => mul_le_mul_of_nonneg_right
    (ht (f g) (Fintype.card Y) Z hz' u) hz'⟩
  intro g l a i k
  refine (blockProduct (fun j => M g j a) (B := B) (fun j => hb g j a) (digit l) i k).trans ?_
  rcases le_total ((Fintype.card Y : ℝ) * B) 1 with h | h
  · exact (pow_le_one₀ (by positivity) h).trans hz
  · exact (pow_le_pow_right₀ h (hlen l)).trans (le_max_right _ _)

end Q484.Upper
