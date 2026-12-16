import Q484.Criterion.BoundedExtension
import Q484.Local.WaveShear

namespace Q484.General
open Q484.Smooth Q484.Local Q484.Criterion MvPolynomial
open scoped Classical

variable {T J W I V F : Type} [Field F] {k : ℕ} (m : ℕ)
    (lift : W → BoundedAlphabet (T × J) k m → Matrix I I F)

noncomputable def boundedLift (w : W)
    (u : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J) : Matrix I I F :=
  if h : boundedLetter m u.1.2 then lift w ((u.1.1,u.2),⟨u.1.2,h⟩) else 0

variable [Fintype I] [DecidableEq I]

theorem boundedLiftRank (places : Finset W) (U₀ corr : Matrix I I F)
    (bad : ↥places → ℕ) {limit : ℕ}
    (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤ bad v + (1-U₀).rank + (1-corr).rank)
    (hb : ∀ v, bad v + (1-U₀).rank ≤ limit) :
    ∀ v ∈ places, ∀ i, (boundedLift m lift v i).rank ≤ limit + (1-corr).rank := by
  intro v hv i
  unfold boundedLift
  split
  · exact (hl ⟨v,hv⟩ _).trans (Nat.add_le_add_right (hb ⟨v,hv⟩) _)
  · simp

theorem boundedLiftFormula (places : Finset W)
    (raw : BoundedAlphabet (T × J) k m → Matrix I I (MvPolynomial V F))
    (π : W → Equiv.Perm I) (corr : Matrix I I F) :
    let out := fun (v : ↥places) u => waveShear (π v.val) (raw u) *
      (waveShear (π v.val) corr).map C + (lift v.val u).map C
    ∀ (v : ↥places) i, boundedExtension m out v i =
      waveShear (π v.val) (boundedExtension m (fun _ : Unit => raw) () i) *
        (waveShear (π v.val) corr).map C + (boundedLift m lift v.val i).map C := by
  intro out v i
  unfold boundedExtension boundedLift
  split
  · rfl
  · have hz : waveShear (π v.val) (0 : Matrix I I (MvPolynomial V F)) = 0 := rfl
    rw [hz, zero_mul, zero_add]
    ext a b
    simp
end Q484.General
