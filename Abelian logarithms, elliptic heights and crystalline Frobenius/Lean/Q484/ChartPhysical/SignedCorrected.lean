import Q484.ChartPhysical.SignedFourier
import Q484.ChartPhysical.SignedMode
import Q484.ChartPhysical.SignedRank
import Q484.General.NodeFactorRank
import Q484.Arch.Translation

namespace Q484.ChartPhysical
open Q484.Arch Q484.FourierCut Q484.Readout Q484.Main Q484.Smooth
open scoped Classical Fin.CommRing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

def BoxOutput {X : Type} [Fintype X] [DecidableEq X] {d J N : ℕ}
    (m L H bits R r : ℕ) (a u v : ℝ) (A : Matrix X X ℂ)
    (U : Matrix (JetIndex d J × (Fin d → Fin N)) X ℂ)
    (V : Matrix X (JetIndex d J × (Fin d → Fin N)) ℂ) : Prop :=
  let I := JetIndex d J × (Fin d → Fin N)
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)
  let n := Fintype.card I
  let k := (Fintype.card X : ℝ)
  ∃ (E : Matrix X X ℂ) (B C : Matrix I I ℂ),
    U * (A - E) * V = B + C ∧
    (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
    C.rank ≤ 2 * d * n / R^40 + r ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ k * (1 / 2 : ℝ)^bits ∧
    ‖T (U * E * V)‖ ≤ n * (k^2 * (u * (1 / 2 : ℝ)^bits * v)) ∧
    ‖T B‖ ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H ∧
    ‖T C‖ ≤ n * (k^2 * (u * (a + (1 / 2 : ℝ)^bits) * v)) +
      (2 * (m : ℝ)^2 + 1)^d * 2^H

variable {n N m L H bits J R : ℕ} [NeZero N] {F : Type} [Field F]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

theorem signedCorrected (τ : F →+* ℂ) (K : ℝ)
    (p : Equiv.Perm (Fin n → ZMod N)) (bad : Finset (FullGrid (Fin n) N))
    (v : Fin d → Fin d → ℂ)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (z : Fin n → F) (raw : Matrix X X (MvPolynomial (Fin n) F))
    (corr lift : Matrix X X F)
    (h : SignedApprox τ m L H bits J K p bad v (raw.map (MvPolynomial.eval z))) :
    let point := fun g : G => Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd))
    let A := ((raw * corr.map MvPolynomial.C + lift.map MvPolynomial.C).map (MvPolynomial.eval z)).map τ
    let V := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∀ (U : Matrix I X ℂ) {a b c : ℝ}, U * V = 1 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ i j, ‖A i j‖ ≤ a) → (∀ i j, ‖U i j‖ ≤ b) → (∀ i j, ‖V i j‖ ≤ c) →
      BoxOutput m L H bits R ((1-corr).rank + lift.rank + bad.card * (jetIndices d J).card)
        a b c A U V := by
  intro point A V U a b c hi ha hb hc hA hU hV
  obtain ⟨coeff,hcoeff,_,_,D,E,heq,hD,hE⟩ := h
  let ν := fun i : JetIndex d J => i.val
  have hν : Function.Injective ν := Subtype.val_injective
  have hrank := Q484.General.node_factor_rank τ z raw corr lift
  have hbox := signedRank ν hν hl hr hn hm coeff hcoeff A _ _ D E U V heq hrank hD hE
    ha hb hc hA hU hV (fun x hx y => signedMode J point v (frequency ν)
      (frequency_injective ν hν) L coeff U hi x (interior_shift ν hl hr hn x hx) y)
  obtain ⟨B,C,hBC,hdiag,hrk,hrest⟩ := hbox
  exact ⟨E,B,C,hBC,hdiag,by rw [← Nat.add_assoc]; exact hrk,hrest⟩

#print axioms signedCorrected
end Q484.ChartPhysical
