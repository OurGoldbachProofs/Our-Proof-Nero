import Q484.Readout.OrbitColumn
import Q484.Smooth.PassiveOrbit

namespace Q484.Readout
open Q484.Smooth
noncomputable section

variable {σ Λ : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    {n N : ℕ} [NeZero N] (full : Finset σ)

def gridLabelA (v : ↥full → Λ → Fin n → ZMod N) (r : ↥full) (l : Λ) :
    (Fin n → ℤ) →+ ℂ := fourierLift (finitePairing (v r l))

def gridLabelB (H : ↥full → Fin n → ℂ) (r : ↥full) : (Fin n → ℤ) →+ ℂ :=
  tangentPairing (H r)

theorem grid_label_column (m : ℕ) (v : ↥full → Λ → Fin n → ZMod N)
    (H : ↥full → Fin n → ℂ) (y : ↥full → Fin m × Λ) (i : Fin n → Fin N) :
    (∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H r p) (y r).1) =
    ∏ r, fullColumn m (gridLabelA full v r) (gridLabelB full H r)
      (fun j => (i j).val) (y r) := by
  apply Finset.prod_congr rfl
  intro r _
  unfold gridLabelA gridLabelB
  simpa only [Int.cast_natCast] using
    (grid_full_column m (v r) (H r) (fun j => ((i j).val : ℤ)) (y r)).symm

theorem grid_label_direction (v : ↥full → Λ → Fin n → ZMod N)
    (H : ↥full → Fin n → ℂ) (p : Fin n) :
    (fun l : ↥full → Λ =>
      (∑ r : ↥full, -(2 * (Real.pi : ℂ) * Complex.I * (v r (l r) p).val / N),
       fun i => if h : i ∈ full then -H ⟨i,h⟩ p else 0)) =
    labelDirection full (gridLabelA full v) (gridLabelB full H) (Pi.single p 1) := by
  funext l
  simp only [labelDirection, gridLabelA, gridLabelB, map_neg, fourierLift_single,
    finitePairing_single, tangentPairing_single, Int.cast_one, one_mul]

end
end Q484.Readout
