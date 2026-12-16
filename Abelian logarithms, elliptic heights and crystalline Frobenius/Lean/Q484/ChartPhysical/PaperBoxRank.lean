import Q484.ChartPhysical.SignedCorrected

namespace Q484.ChartPhysical
open Q484.Arch Q484.FourierCut Q484.Smooth Q484.Local
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {d J N m L R H bits bad : ℕ} {F G : Type}
    [Field F] [Fintype G] [DecidableEq G]
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

/-- Original shifts in the same frequency boxes as the polynomial samples. -/
theorem paperBoxRank (τ : F →+* ℂ) (point : G → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (raw corr : Matrix X X F) (coeff : (Fin d → ℤ) → ℂ)
    (hcoeff : ∀ u, ‖coeff u‖ ≤ (2:ℝ)^H) (D E : Matrix X X ℂ)
    (heq : raw.map τ =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
        (gridFourier L (fun g u => coeff u * realPhase (point g) u)
          (complexSymbol v axisFrequency)) + D + E)
    (hD : D.rank ≤ bad * (jetIndices d J).card)
    (hE : ∀ i j, ‖E i j‖ ≤ (1/2:ℝ)^bits) :
    let A := (raw * corr).map τ
    let V := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∀ (U : Matrix I X ℂ) {a b c : ℝ}, U * V = 1 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ i j, ‖A i j‖ ≤ a) → (∀ i j, ‖U i j‖ ≤ b) → (∀ i j, ‖V i j‖ ≤ c) →
      BoxOutput m L H bits R ((1-corr).rank + bad * (jetIndices d J).card) a b c A U V := by
  intro A V U a b c hi ha hb hc hA hU hV
  have hrank : (A - raw.map τ).rank ≤ (1-corr).rank := by
    have h : A - raw.map τ = ((-raw) * (1 - corr)).map τ := by
      rw [neg_mul, mul_sub, mul_one, neg_sub]
      apply Matrix.ext
      intro i j
      exact (map_sub τ ((raw * corr) i j) (raw i j)).symm
    rw [h]
    exact (wave_rank_scalar τ _).trans (Matrix.rank_mul_le_right _ _)
  let ν := fun i : JetIndex d J => i.val
  have hν : Function.Injective ν := Subtype.val_injective
  obtain ⟨B,C,hBC,hdiag,hrk,hrest⟩ :=
    signedRank ν hν hl hr hn hm coeff hcoeff A _ _ D E U V heq hrank hD hE
      ha hb hc hA hU hV (fun x hx y => signedMode J point v (frequency ν)
        (frequency_injective ν hν) L coeff U hi x (interior_shift ν hl hr hn x hx) y)
  exact ⟨E,B,C,hBC,hdiag,by rw [← Nat.add_assoc]; exact hrk,hrest⟩

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperBoxRank
