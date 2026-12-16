import Q484.Stopping.JointSelected
import Q484.Stopping.JointFrequency

namespace Q484.Stopping
open Q484.Smooth
open scoped Classical

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Fintype R] [DecidableEq R]
    {m k N n : ℕ} [NeZero N]

theorem joint_grid_card (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (hi : S.index = m) (key : Fin n ≃ R × κ) :
    Fintype.card (R → Fin m × Multiplicative S) = Fintype.card (Fin n → Fin N) := by
  have he := Fintype.card_congr key
  rw [Fintype.card_fin, Fintype.card_prod] at he
  have hc := index_card_multiplicative S m hi
  rw [Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative (κ → ZMod N) ≃ (κ → ZMod N)), Fintype.card_fun, ZMod.card] at hc
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← hc, ← pow_mul, he, mul_comm (Fintype.card R), Fintype.card_fin]

set_option maxHeartbeats 1800000 in
theorem joint_grid_input (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (h : κ → ℂ) (hs : sampledBounds h m k N S) (key : Fin n ↪ R × κ) :
    let A := jointMatrix (fun _ : R => sampleForward (latticePair S) (latticeNode h) m)
    let b := Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card R
    let v := fun (r : R) (g : Multiplicative S) (p : Fin n) =>
      if (key p).1 = r then g.toAdd.val (key p).2 else 0
    let H := fun (r : R) (p : Fin n) => if (key p).1 = r then h (key p).2 else 0
    ∃ D : Matrix (R → Multiplicative (κ → ZMod N)) (R → Fin m × Multiplicative S) ℂ,
      D * A = 1 ∧ A * D = 1 ∧ (∀ y i, ‖A y i‖ ≤ b) ∧ (∀ i y, ‖D i y‖ ≤ b) ∧
      ∀ y i, A y (jointFrequency key i) = ∏ r, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * H r p) (y r).1 := by
  intro A b v H
  exact joint_selected S h hs (jointFrequency key) v H (jointFrequency_char S key)
    (jointFrequency_node h key)

end Q484.Stopping
