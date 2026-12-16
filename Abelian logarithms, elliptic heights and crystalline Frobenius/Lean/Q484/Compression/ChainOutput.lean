import Q484.Compression.ChainBudget
import Q484.Compression.StationError

namespace Q484.Compression
open Q484.Smooth

variable {I E S W L : Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W]

noncomputable def stationCost (n : ℕ) (B : ℝ) (terms : List (ℂ × List L)) : ℝ :=
  (terms.map fun t => ‖t.1‖ * ((n : ℝ)^t.2.length *
    (t.2.length + 1 : ℕ) * B^t.2.length)).sum

theorem stationCost_mul (n : ℕ) (B δ : ℝ) (terms : List (ℂ × List L)) :
    (terms.map fun t => ‖t.1‖ * ((n : ℝ)^t.2.length *
      (t.2.length + 1 : ℕ) * B^t.2.length * δ)).sum = stationCost n B terms * δ := by
  unfold stationCost
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, add_mul, mul_assoc ‖t.1‖]

theorem chain_output (U V : L → Matrix I I ℂ) (terms : S → List (ℂ × List L))
    (corr : S → Matrix I I ℂ) (word : W → List S)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ)
    (B R P C x y z loss : ℝ)
    (hB : 1 ≤ B) (hd : 0 ≤ x+y+z) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l i j, entryApprox B (x+y+z) (U l i j) (V l i j))
    (hu : ∀ s i j, ‖(station U (terms s) + corr s) i j‖ ≤ R)
    (hv : ∀ s i j, ‖(station V (terms s) + corr s) i j‖ ≤ R)
    (ho : ∀ i j, ‖out i j‖ ≤ R) (hi : ∀ i j, ‖input i j‖ ≤ R)
    (hs : ∀ s, stationCost (Fintype.card I) B (terms s) ≤ P)
    (hw : ∀ w, (Fintype.card I : ℝ) * R *
      ((Fintype.card I : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (W × E × E) : ℝ) * C ≤ (2 : ℝ) ^ loss) :
    Real.sqrt (∑ a, ‖slice (fun s => station U (terms s) + corr s) word out input a -
      slice (fun s => station V (terms s) + corr s) word out input a‖ ^ 2) ≤
        (x+y+z) * (2 : ℝ) ^ loss := by
  refine frobenius_budget _ _ x y z loss C hd hc ?_ hcost
  intro a
  refine (slice_error _ _ word out input R (P * (x+y+z)) ?_ ho hi
    (mul_nonneg hp hd) a).trans ?_
  · intro s i j
    refine ⟨hu s i j, hv s i j, ?_⟩
    have e := rounded_station_error U V B (x+y+z) hB hd h (terms s) (corr s) i j
    rw [stationCost_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (hs s) hd)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw a.1) hd

end Q484.Compression
