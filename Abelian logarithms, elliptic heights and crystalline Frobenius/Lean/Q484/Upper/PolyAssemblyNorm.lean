import Q484.Upper.PolyAssembly
import Q484.Upper.PolyWordNorm

namespace Q484.Upper

variable {Ξ R Y D A F : Type} [Fintype R] [DecidableEq A] [NormedField F]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U U' : Ξ × R → Matrix D D F) (mask : Ξ → Matrix Y Y F) {B δ : ℝ}

theorem fusedLetterNorm (l : Ξ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hU : left l = true → ∀ r i j, ‖U (l,r) i j‖ ≤ B ∧ ‖U' (l,r) i j‖ ≤ B ∧
      ‖U (l,r) i j - U' (l,r) i j‖ ≤ δ)
    (hm : left l = false → ∀ i j, ‖mask l i j‖ ≤ B) (i j : Y) :
    ‖fusedLetter left key row U mask l i j‖ ≤ B^(Fintype.card R + 1) ∧
    ‖fusedLetter left key row U' mask l i j‖ ≤ B^(Fintype.card R + 1) ∧
    ‖fusedLetter left key row U mask l i j - fusedLetter left key row U' mask l i j‖ ≤
      δ * (Fintype.card R : ℝ) * B^Fintype.card R := by
  have hb := zero_le_one.trans hB
  have hd : 0 ≤ δ * (Fintype.card R : ℝ) * B^Fintype.card R := by positivity
  cases hl : left l with
  | false =>
    have h := (hm hl i j).trans (show B ≤ B^(Fintype.card R + 1) by
      simpa only [pow_one] using pow_le_pow_right₀ hB (Nat.le_add_left 1 (Fintype.card R)))
    simp [fusedLetter, hl, h, hd]
  | true =>
    by_cases hk : key i = key j
    · simp only [fusedLetter, Matrix.of_apply, hl, if_true, hk]
      have hh := fun r => hU hl r (row i r) (row j r)
      have h := polyTensorNorm (fun r => U (l,r) (row i r) (row j r))
        (fun r => U' (l,r) (row i r) (row j r)) hB hδ hh
      have h' := polyTensorNorm (fun r => U' (l,r) (row i r) (row j r))
        (fun r => U' (l,r) (row i r) (row j r)) hB hδ
        (fun r => ⟨(hh r).2.1,(hh r).2.1, by simpa using hδ⟩)
      have hp := pow_le_pow_right₀ hB (Nat.le_succ (Fintype.card R))
      exact ⟨h.1.trans hp,h'.1.trans hp,by rw [mul_comm δ]; exact h.2⟩
    · have hp := pow_nonneg hb (Fintype.card R + 1)
      simp [fusedLetter, hl, hk, hp, hd]

theorem fusedWordNorm [Fintype Y] [DecidableEq Y] (L : List Ξ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hU : ∀ l ∈ L, left l = true → ∀ r i j, ‖U (l,r) i j‖ ≤ B ∧ ‖U' (l,r) i j‖ ≤ B ∧
      ‖U (l,r) i j - U' (l,r) i j‖ ≤ δ)
    (hm : ∀ l ∈ L, left l = false → ∀ i j, ‖mask l i j‖ ≤ B) (i j : Y) :
    let C := max 1 (Fintype.card Y : ℝ) * B^(Fintype.card R + 1)
    ‖(L.map (fusedLetter left key row U mask)).prod i j‖ ≤ C^L.length ∧
    ‖(L.map (fusedLetter left key row U' mask)).prod i j‖ ≤ C^L.length ∧
    ‖(L.map (fusedLetter left key row U mask)).prod i j -
      (L.map (fusedLetter left key row U' mask)).prod i j‖ ≤
      (L.length : ℝ) * (δ * (Fintype.card R : ℝ) * B^Fintype.card R) * C^L.length := by
  have hb := zero_le_one.trans hB
  have hd : 0 ≤ δ * (Fintype.card R : ℝ) * B^Fintype.card R := by positivity
  have hp : 1 ≤ B^(Fintype.card R + 1) := one_le_pow₀ hB
  have hh := fun l hl => fusedLetterNorm left key row U U' mask l hB hδ (hU l hl) (hm l hl)
  have h := polyWordNorm (fusedLetter left key row U mask) (fusedLetter left key row U' mask)
    L hp hd hh i j
  have h' := polyWordNorm (fusedLetter left key row U' mask) (fusedLetter left key row U' mask)
    L hp hd (fun l hl a b => ⟨(hh l hl a b).2.1,(hh l hl a b).2.1,by simpa using hd⟩) i j
  exact ⟨h.1,h'.1,h.2⟩

end Q484.Upper
