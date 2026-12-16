import Q484.Smooth.CoordinatePhase
import Q484.Readout.LabelGrid

namespace Q484.Smooth
open Q484.Readout

variable {σ Λ κ W : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype κ] [DecidableEq κ] {n k N : ℕ} [NeZero N]
    (full : Finset σ) (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))

noncomputable def gridCoefficient (w : W) :
    (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ) :=
  Function.extend key (fun p l =>
    (∑ r : ↥full, -(2 * (Real.pi : ℂ) * Complex.I * (v r (l r) p).val / N),
      fun i => if h : i ∈ full then -H ⟨i,h⟩ p else 0)) (rest w)

theorem gridCoefficient_direction (b : W → Fin k → κ → ℂ) (p : Fin n) :
    coordinatePhase (gridCoefficient full key v H rest) b (key p)
        ⟨Finset.univ, Finset.mem_univ _⟩ =
      fun _ : W => labelDirection full (gridLabelA full v) (gridLabelB full H)
        (Pi.single p 1) := by
  apply coordinatePhase_full
  intro w
  unfold gridCoefficient
  rw [key.injective.extend_apply]
  exact grid_label_direction full v H p

end Q484.Smooth
