import Q484.Upper.SelectedLetters
import Q484.Smooth.PassiveTransport

namespace Q484.Upper
open Q484.Smooth Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {σ Λ W X K T Y : Type} [Field K] [CharZero K]
  [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k N H : ℕ} [NeZero N]

theorem passiveEntry {I J : Type} (e : I ≃ Fin H × Y) (f : J ≃ Fin H × Y)
    (U : Matrix (Fin H) (Fin H) ℂ) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i j, ‖U i j‖ ≤ b) :
    ∀ i j, ‖passiveTransport e f U i j‖ ≤ b := by
  intro i j
  change ‖U (e i).1 (f j).1 * (1 : Matrix Y Y ℂ) (e i).2 (f j).2‖ ≤ b
  by_cases h : (e i).2 = (f j).2
  · simpa [Matrix.one_apply,h] using hu (e i).1 (f j).1
  · simpa [Matrix.one_apply,h] using hb

theorem passiveCharts (τ : K →+* ℂ) (full : Finset σ) (m J : ℕ)
    (e : X ≃ Fin H × Y) (f : CouplingColumns full m J Λ W k N ≃ Fin H × Y)
    (U V : T → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1)
    (Z₁ : T → (Fin k → ℤ) → Matrix X X K) (Z₂ : T → Finset (Fin k) → Matrix X X K)
    (q : T → ↥(Finset.univ : Finset (Finset (Fin k))) →
      W → (↥full → Λ) → ℂ × (σ → ℂ)) (r : ℕ) (ε A B b c B₃ : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : ∀ t i j, ‖U t i j‖ ≤ b)
    (hv : ∀ t i j, ‖V t i j‖ ≤ c) :
    let S := (Finset.univ : Finset (Finset (Fin k)))
    let z := fun t s (i : Fin k → Fin N) => signedPhase
      (fun x => ∑ a : ↥S, (∏ j ∈ a.val, x j) • q t a) s (fun j => (i j).val)
    let L := J + full.card * (m-1)
    let bound := max 1 (A * ((L : ℝ) * (1 + Fintype.card σ * max 0 B)^L))
    let d := Fintype.card (CouplingColumns full m J Λ W k N)
    let C := fun t => passiveTransport e f (U t)
    let R := fun t => passiveTransport f e (V t)
    let P := fun t l => C t * selectionAlphabet N S (q t)
      (spectatorAction W (labelAction full m J)) l * R t
    let Z := fun tl : T × ((Fin k → ℤ) ⊕ Finset (Fin k)) => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    (∀ t s i w l, ‖Complex.exp (z t s i w l).1‖ ≤ A) →
    (∀ t s i w l j, ‖(z t s i w l).2 j‖ ≤ B) →
    (d : ℝ) * ((d * (b * bound)) * c) ≤ B₃ →
    (∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) →
      Nonempty (ShiftChart τ (Z₁ t v) (C t) v r ε)) →
    (∀ t s, Nonempty (CouplingChart τ (Z₂ t s) full m J (C t) (R t) S (q t) s r ε)) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B₃) ∧
    (∀ t l, boundedLetter m l → ∃ E F : Matrix X X ℂ, (Z (t,l)).map τ = P t l + E + F ∧
      E.rank ≤ r ∧ ∀ i j, ‖F i j‖ ≤ ε) := by
  intro S z L bound d C R P Z hA hB hd left right
  have hP : ∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B₃ := by
    intro t l _
    exact rightNorm (N:=N) full m J S (q t) A B b c B₃ (C t) (R t)
      (passiveEntry e f (U t) hb (hu t)) (passiveEntry f e (V t) hc (hv t))
      (hA t) (hB t) hd l
  refine ⟨hP, ?_⟩
  intro t l hl
  obtain ⟨E,F,he,hr,_,hε⟩ := selectedLetters τ full m J C R
    (fun t => passiveTransport_mul e f (U t) (V t) (huv t)) Z₁ Z₂ q P
    (fun _ _ => rfl) hP left right t l hl
  exact ⟨E,F,he,hr,hε⟩

end Q484.Upper
