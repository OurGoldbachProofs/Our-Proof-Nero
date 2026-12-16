import Q484.Upper.Chain

namespace Q484.TraceNext
open Q484.Tensor Q484.Compression

variable {L : Type*}

private theorem sum_charge {α : Type*} (xs : List α) (cost : α → ℕ) (B C : ℝ)
    (h : ∀ a ∈ xs, (cost a : ℝ) * B ≤ C) :
    ((xs.map cost).sum : ℝ) * B ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm ((xs.length : ℝ) * C)]
    exact add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- §2.3. A station uses the rank of its initial correction once. A padded
empty word pays for the missing dimensions, without a bound on its scalar. -/
theorem station_rank_bound (terms : List (ℂ × List L)) (cost : L → ℕ)
    (dim extra corr rank : ℕ) (R W : ℝ)
    (hR : 1 ≤ R) (hW : 0 ≤ W) (hscale : 12 * W ≤ R)
    (hterms : (terms.length : ℝ) ≤ 3 * R)
    (hlen : ∀ t ∈ terms, (t.2.length : ℝ) ≤ R)
    (hextra : (extra : ℝ) * R^3 ≤ dim)
    (hletter : ∀ l, (cost l : ℝ) * R^3 ≤ dim)
    (hcorr : 2 * (corr : ℝ) * W ≤ dim)
    (hcharge : rank ≤ corr +
      ((terms.map fun t => if t.2.isEmpty then extra else 0).sum +
       (terms.map fun t => (t.2.map cost).sum).sum)) :
    (rank : ℝ) * W ≤ dim := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 ≤ (dim : ℝ) := Nat.cast_nonneg _
  let loss := (terms.map fun t => if t.2.isEmpty then extra else 0).sum +
    (terms.map fun t => (t.2.map cost).sum).sum
  have h₁ := sum_charge terms (fun t => if t.2.isEmpty then extra else 0)
    (R^3) (R * dim) (by
      intro t _
      split
      · exact hextra.trans (le_mul_of_one_le_left hd hR)
      · simp only [Nat.cast_zero, zero_mul]
        positivity)
  have h₂ := sum_charge terms (fun t => (t.2.map cost).sum) (R^3) (R * dim) (by
    intro t ht
    exact (sum_charge t.2 cost (R^3) dim (fun l _ => hletter l)).trans
      (mul_le_mul_of_nonneg_right (hlen t ht) hd))
  have h₃ : (loss : ℝ) * R^3 ≤ 6 * R^2 * dim := by
    unfold loss
    rw [Nat.cast_add, add_mul]
    have ht := mul_le_mul_of_nonneg_right hterms (show 0 ≤ R * dim by positivity)
    exact (add_le_add (h₁.trans ht) (h₂.trans ht)).trans_eq (by ring)
  have h₄ : 2 * (loss : ℝ) * W ≤ dim := by
    apply le_of_mul_le_mul_right _ (show 0 < 6 * R^2 by positivity)
    calc
      _ = (loss : ℝ) * R^2 * (12 * W) := by ring
      _ ≤ (loss : ℝ) * R^2 * R := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (loss : ℝ) * R^3 := by ring
      _ ≤ 6 * R^2 * dim := h₃
      _ = _ := mul_comm _ _
  have hc : (rank : ℝ) ≤ (corr : ℝ) + loss := by exact_mod_cast hcharge
  exact (mul_le_mul_of_nonneg_right hc hW).trans (by linarith only [hcorr,h₄])

variable {X H A I S : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]

/-- One common bound for every station and symbol, in the same padded
coordinates as the model in Upper.orbit_chain. -/
theorem station_rank_all
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hp : p * i = 1) (V : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : S → List (ℂ × List L)) (corr : S → Matrix X X ℂ)
    (R W : ℝ) (hR : 1 ≤ R) (hW : 0 ≤ W) (hscale : 12 * W ≤ R)
    (hterms : ∀ a, ((terms a).length : ℝ) ≤ 3 * R)
    (hlen : ∀ a, ∀ t ∈ terms a, (t.2.length : ℝ) ≤ R)
    (hextra : ((Fintype.card ((H × A) × I) - Fintype.card X : ℕ) : ℝ) * R^3 ≤
      Fintype.card ((H × A) × I))
    (hletter : ∀ l, ((i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank : ℝ)
      * R^3 ≤ Fintype.card ((H × A) × I))
    (hcorr : ∀ a, 2 * ((corr a).rank : ℝ) * W ≤ Fintype.card ((H × A) × I)) :
    ∀ a, ((i * (station V (terms a) + corr a) * p - repeatedBlock I
      (Matrix.blockDiagonal (fun b => station (fun l => M l b) (terms a)))).rank : ℝ)
      * W ≤ Fintype.card ((H × A) × I) := by
  intro a
  have hc := station_compression i p hp V M (terms a) (corr a)
  rw [rank_projection_sub_one i p hp] at hc
  exact station_rank_bound (terms a)
    (fun l => (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank)
    _ _ _ _ R W hR hW hscale (hterms a) (hlen a) hextra hletter (hcorr a) hc

end Q484.TraceNext
