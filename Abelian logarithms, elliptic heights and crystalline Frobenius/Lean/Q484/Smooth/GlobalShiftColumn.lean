import Q484.Corners.JetShift
import Q484.Compression.LocalShift

namespace Q484.Smooth
open Q484.Corners Q484.Compression
open scoped Classical

variable {α β G X T Y : Type} {d N k J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)

theorem globalShiftInside (w : α × β → JetIndex d J) (x : Fin k → Fin N)
    (hx : x ∉ crossingRows N (-b)) :
    fullJetLift q (jetBoxEquiv q hq e J (w,x)) =
      fullJetLift q (jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)) + b ∘ e.symm := by
  funext t
  obtain ⟨i,rfl⟩ := e.surjective t
  simp only [Pi.add_apply, Function.comp_apply, e.symm_apply_apply, jetBox_lift,
    boxPosition, shiftLetters_inside (-b) x hx i, Pi.neg_apply]
  ring

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype G]
    [Fintype T] [Fintype Y] [DecidableEq T] [DecidableEq Y]

include hq in
theorem globalShiftColumn
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ) (i : X) (a : T) (y : Y)
    (f f' : α × β → JetIndex d J × G)
    (hf : fullJetLift q f = fullJetLift q f' + b ∘ e.symm) :
    (U * registerShift T (registerShift Y (jetShift q e J b))) i (a,y,f) = U i (a,y,f') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a,y,f')]
  · simp [registerShift, jetShift, hf]
  · rintro ⟨a',y',g⟩ _ hne
    by_cases ha : a' = a
    · subst a'
      by_cases hy : y' = y
      · subst y'
        have hn : fullJetLift q f ≠ fullJetLift q g + b ∘ e.symm := by
          intro h
          have hg := jetShift_lift_injective q hq e J (add_right_cancel (h.symm.trans hf))
          exact hne (by rw [hg])
        simp [registerShift, jetShift, hn]
      · simp [registerShift, hy]
    · simp [registerShift, ha]
  · simp

theorem globalShiftColumn_inside
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ) (i : X) (a : T) (y : Y)
    (w : α × β → JetIndex d J) (x : Fin k → Fin N) (hx : x ∉ crossingRows N (-b)) :
    (U * registerShift T (registerShift Y (jetShift q e J b))) i
      (a,y,jetBoxEquiv q hq e J (w,x)) =
      U i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)) :=
  globalShiftColumn q hq e b U i a y _ _ (globalShiftInside q hq e b w x hx)

end Q484.Smooth
