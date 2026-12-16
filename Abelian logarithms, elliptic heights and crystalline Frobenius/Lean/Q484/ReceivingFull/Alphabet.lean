import Q484.General.BoundedLift
import Q484.Local.DiscCutoffBudget

namespace Q484.ReceivingFull
open Q484.Criterion Q484.Smooth Q484.General Q484.Local
open scoped Classical

variable {T J I F : Type} {k : ℕ}

noncomputable def boundedPick (m : ℕ)
    (r : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J) : BoundedAlphabet (T × J) k m :=
  ((r.1.1,r.2), if h : boundedLetter m r.1.2 then ⟨r.1.2,h⟩ else ⟨.inr ∅, trivial⟩)

theorem boundedPick_apply (m : ℕ) (t : T) (a : (Fin k → ℤ) ⊕ Finset (Fin k))
    (ha : boundedLetter m a) (r : J) :
    boundedPick m ((t,a),r) = ((t,r),⟨a,ha⟩) := by
  simp [boundedPick,ha]

theorem marked_match [Field F] [Fintype I] (m : ℕ)
    (Z : BoundedAlphabet (T × J) k m → Matrix I I F) (U₀ : Matrix I I F)
    (t : T) (a : (Fin k → ℤ) ⊕ Finset (Fin k)) (ha : boundedLetter m a)
    (_ : a.isLeft = true) (r : J) :
    boundedLift m (fun _ : Unit => Z) () ((t,a),r) * U₀ =
      Z (boundedPick m ((t,a),r)) * U₀ := by
  rw [boundedPick_apply m t a ha r]
  simp [boundedLift,ha]

theorem cutoff82 (bits d J : ℕ) (H δ P : ℝ)
    (hc : bits * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ) ≤
      2 * P * Real.log 2) :
    discCutoff bits d J H δ (2*P) ≤ ⌈82 * P⌉₊ := by
  unfold discCutoff
  apply Nat.ceil_mono
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith

#print axioms marked_match
#print axioms cutoff82
end Q484.ReceivingFull
