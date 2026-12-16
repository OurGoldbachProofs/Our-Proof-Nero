import Q484.ChartPhysical.SignedCorrected
import Q484.ChartPhysical.SignedTotalRank
import Q484.ChartPhysical.SignedShear
import Q484.ChartPhysical.SignedValue

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Local MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F] [NumberField F]
    {d J N n m L H bits tubes : ℕ}
local notation "I" => JetIndex d J × (Fin d → Fin N)

theorem signedApplied (U : Matrix I X ℂ) (V : Matrix X I ℂ) (hi : U * V = 1) (hi' : V * U = 1)
    (ψ : F →+* ℂ) (z : Fin n → ℤ) (raw : Matrix X X (MvPolynomial (Fin n) F))
    {u v R : ℝ} (hR : 1 ≤ R) (ht : tubes * ⌊R⌋₊^40 ≤ Fintype.card X)
    (boxes : ∀ corr lift : Matrix X X F,
      let A := ((raw * corr.map C + lift.map C).map (eval (fun i => (z i : F)))).map ψ
      ∀ a : ℝ, 0 ≤ a → (∀ i j, ‖A i j‖ ≤ a) →
        BoxOutput m L H bits ⌊R⌋₊ ((1-corr).rank + lift.rank + tubes) a u v A U V)
    (π : Equiv.Perm X) (corr lift : Matrix X X F)
    {c c₀ bad : ℕ} (hl : lift.rank ≤ bad + (1-corr).rank)
    (hc : (1-corr).rank * ⌊R^31⌋₊ ≤ 2*c*Fintype.card X)
    (hb : bad * ⌊R^31⌋₊ ≤ Fintype.card X*(1+c₀))
    {S B P T W : ℝ} (hS : 0 ≤ S) (hB : 1 ≤ B) (hz : ∀ i, |(z i:ℝ)| ≤ B)
    (hε : (Fintype.card X : ℝ) * (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T))
    (hmain : (2*(m:ℝ)^2+1)^d * 2^H ≤ W) :
    let shift := waveShear π raw * (waveShear π corr).map (C : F →+* MvPolynomial (Fin n) F) +
      lift.map (C : F →+* MvPolynomial (Fin n) F)
    (∀ i j, ((shift i j).totalDegree:ℝ) ≤ S) →
    (∀ (τ : InfinitePlace F) i j a, ‖τ.embedding ((shift i j).coeff a)‖ ≤ Real.exp S) →
    let A := ((shift.submatrix π.symm π.symm).map (eval (fun i => (z i : F)))).map ψ
    let size := (Fintype.card X:ℝ)
    let norm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)
    ∃ (E : Matrix X X ℂ) (D M : Matrix I I ℂ),
      U * (A-E) * V = D + M ∧
      (∀ x y, frequencyBox L ⌊R⌋₊ x ≠ frequencyBox L ⌊R⌋₊ y → D x y = 0) ∧
      M.rank * ⌊R⌋₊^31 ≤ (2*d+4*c+c₀+2)*Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-P*R^T) ∧
      ‖norm D‖ ≤ W ∧
      ‖norm M‖ ≤ size * (size^2 * (u * ((S+1)^n * Real.exp S * B^S + (1/2:ℝ)^bits) * v)) + W := by
  intro shift hd hcoef A size norm
  have hdim : Fintype.card I = Fintype.card X := by
    apply le_antisymm
    · have h := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
      rwa [hi,Matrix.rank_one] at h
    · have h := (Matrix.rank_mul_le_left V U).trans (Matrix.rank_le_card_width V)
      rwa [hi',Matrix.rank_one] at h
  obtain ⟨hd',hc'⟩ := signedShearBounds π raw corr lift S hd hcoef
  have h := boxes corr (lift.submatrix π.symm π.symm) ((S+1)^n * Real.exp S * B^S)
    (by positivity) (fun i j => signedValue _ (hd' i j) (fun σ => hc' σ i j) ψ z hz hB)
  rw [signedShearRank] at h
  obtain ⟨E,D,M,he,hdiag,hr,herr,_,hD,hM⟩ := h
  rw [hdim] at hr hM
  refine ⟨E,D,M,?_,hdiag,signedTotalRank hR hr ht hl hc hb,herr.trans hε,hD.trans hmain,
    hM.trans (add_le_add le_rfl hmain)⟩
  unfold A shift
  rw [signedShear]
  exact he

#print axioms signedApplied
end Q484.ChartPhysical
