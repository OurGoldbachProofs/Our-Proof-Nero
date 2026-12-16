import Q484.TraceNext.Rank

namespace Q484.TraceNext
open Q484.Tensor Q484.Compression

variable {L : Type*}
variable {X H A I S : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]

/-- One common bound for every station and symbol, in the same padded
coordinates as the model in Upper.orbit_chain. -/
theorem station_rank_width
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (V : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : S → List (ℂ × List L)) (corr : S → Matrix X X ℂ)
    (R W : ℝ) (hR : 1 ≤ R) (hW : 0 < W) (hscale : 12 * W ≤ R)
    (hterms : ∀ a, ((terms a).length : ℝ) ≤ 3 * R)
    (hlen : ∀ a, ∀ t ∈ terms a, (t.2.length : ℝ) ≤ R)
    (hextra : ((Fintype.card ((H × A) × I) - Fintype.card X : ℕ) : ℝ) * R^3 ≤
      Fintype.card ((H × A) × I))
    (hletter : ∀ l, ((i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank : ℝ)
      * R^3 ≤ Fintype.card ((H × A) × I))
    (hcorr : ∀ a, 2 * ((corr a).rank : ℝ) * W ≤ Fintype.card ((H × A) × I)) :
    ∀ a, (corr a).rank +
      (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
       ((terms a).map fun t => (t.2.map fun l =>
         (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum) ≤
       ⌊(Fintype.card ((H × A) × I) : ℝ) / W⌋₊ := by
  intro a
  apply Nat.le_floor
  apply (le_div_iff₀ hW).mpr
  exact station_rank_bound (terms a)
    (fun l => (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank)
    (Fintype.card ((H × A) × I)) (Fintype.card ((H × A) × I) - Fintype.card X)
    (corr a).rank _ R W hR hW.le hscale (hterms a) (hlen a) hextra hletter (hcorr a) le_rfl

theorem width_rank_fraction (H A I : Type*) [Fintype H] [Fintype A] [Fintype I]
    {W : ℝ} (hw : 0 < W) :
    (⌊(Fintype.card ((H × A) × I) : ℝ) / W⌋₊ : ℝ) ≤
      Fintype.card ((H × A) × I) * W⁻¹ := by
  rw [← div_eq_mul_inv]
  exact Nat.floor_le (by positivity)

end Q484.TraceNext
