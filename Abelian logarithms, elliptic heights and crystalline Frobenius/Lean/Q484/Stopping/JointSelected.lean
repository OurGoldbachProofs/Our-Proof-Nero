import Q484.Stopping.ActualSampling
import Q484.Smooth.JetSampling

namespace Q484.Stopping
open Q484.Smooth
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem joint_selected {κ R : Type} [Fintype κ] [DecidableEq κ] [Fintype R]
    [DecidableEq R] {m k N n : ℕ} [NeZero N]
    (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (h : κ → ℂ) (hs : sampledBounds h m k N S)
    (f : (Fin n → Fin N) ↪ (R → Multiplicative (κ → ZMod N)))
    (v : R → Multiplicative S → Fin n → ZMod N) (H : R → Fin n → ℂ)
    (hc : ∀ r i g, (latticePair S (f i r) g : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r g p).val / N))
    (hx : ∀ r i, latticeNode h (f i r) = ∑ p, ((i p).val : ℂ) * H r p) :
    let A := jointMatrix (fun _ : R => sampleForward (latticePair S) (latticeNode h) m)
    let b := Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card R
    ∃ D : Matrix (R → Multiplicative (κ → ZMod N)) (R → Fin m × Multiplicative S) ℂ,
      D * A = 1 ∧ A * D = 1 ∧ (∀ y i, ‖A y i‖ ≤ b) ∧ (∀ i y, ‖D i y‖ ≤ b) ∧
      ∀ y i, A y (f i) = ∏ r, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * H r p) (y r).1 := by
  intro A b
  obtain ⟨L,hda,had,ha,hd⟩ := hs
  obtain ⟨hl,hr,hlb,hrb⟩ := sampleSwap (latticePair S) (latticeNode h) L hda had ha hd
  refine ⟨jointMatrix (fun _ : R => sampleBackward L),
    jointMatrix_mul _ _ (fun _ => hl), jointMatrix_mul _ _ (fun _ => hr),
    jointMatrix_bound _ (fun _ => hlb), jointMatrix_bound _ (fun _ => hrb), ?_⟩
  intro y i
  unfold A jointMatrix
  apply Finset.prod_congr rfl
  intro r _
  exact sampleGridColumn m _ _ (fun i => f i r) (v r) (H r) (hc r) (hx r) (y r) i

end Q484.Stopping
