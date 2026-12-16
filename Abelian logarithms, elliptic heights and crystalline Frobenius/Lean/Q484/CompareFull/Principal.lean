import Q484.ExtensionsFull.Frob
import Q484.Smooth.Relative

namespace Q484.CompareFull
open Q484.Tensor Q484.Smooth Q484.Criterion Q484.ExtensionsFull

theorem principalRead {H m N s : ℕ} {I K : Type} [Fintype I] [DecidableEq I]
    [Field K] [NumberField K] [Nonempty (sliceData H m N s)]
    (σ : K →ₐ[ℚ] ℂ) (ops : Fin (m*s) × Bool → Matrix I I K)
    (out : Matrix (sliceEndpoint H m N s) I K)
    (input : Matrix I (sliceEndpoint H m N s) K)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hf : Real.sqrt (∑ a, ‖σ (sliceK ops word out input a) - exactTest N s m H a‖^2) ≤ ε)
    (X Z : EuclideanSpace ℂ (ReadIndex H m N s))
    (hx : ∀ i j, X (i,j) = σ (readMatrix (sliceMatrix ops word out input) (i,j)))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j) :
    ‖X - Z‖ ≤ ε * ‖Z‖ := by
  have hread (p : ReadIndex H m N s) :
      (X - Z) p = σ (sliceK ops word out input (sliceCoords H m N s p)) -
        exactTest N s m H (sliceCoords H m N s p) := by
    obtain ⟨i,j⟩ := p
    change X (i,j) - Z (i,j) = _
    rw [hx,hz,sliceIdentity]
    exact congrArg (fun x => σ x - stationIdentity i j) (sliceStation_eq ops out input i j)
  have htest (p : ReadIndex H m N s) :
      Z p = exactTest N s m H (sliceCoords H m N s p) := by
    obtain ⟨i,j⟩ := p
    rw [hz,sliceIdentity]
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only [hread,htest]
  rw [Equiv.sum_comp (sliceCoords H m N s)
    (fun a => ‖σ (sliceK ops word out input a) - exactTest N s m H a‖^2),
    Equiv.sum_comp (sliceCoords H m N s) (fun a => ‖exactTest N s m H a‖^2)]
  exact hf.trans (le_mul_of_one_le_right hε (exactTest_norm_ge_one N s m H))

end Q484.CompareFull
