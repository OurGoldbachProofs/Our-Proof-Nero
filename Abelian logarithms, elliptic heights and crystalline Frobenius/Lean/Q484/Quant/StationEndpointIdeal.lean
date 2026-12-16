import Q484.Smooth.Principal
import Q484.Smooth.SliceDimension
import Q484.Smooth.SliceWord
import Q484.Smooth.StationDen
import Q484.Smooth.WaveTransfer
import Q484.Tensor.SliceSelect

namespace Q484.Quant
open NumberField Q484.Tensor Q484.Smooth
open scoped Classical NumberField

variable {F State : Type} [Field F] [NumberField F] [Fintype State] [DecidableEq State]
  {height rows sizeN window : ℕ}

/-- Only source entries at sampled indices require a common denominator. -/
theorem stationEndpointIdeal (y : ℝ) (bits : ℕ) (E : Ideal (𝓞 F)) (hE : E ≠ ⊥)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix State State F)
    (out : Matrix (sliceEndpoint height rows sizeN window) State F)
    (input : Matrix State (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hsource : ∀ t k, k ∈ waveIndices y → ∀ i j,
      IdealClears E (source t (index t k) i j)) :
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
    (D^2 * E)^(rows*window+2) ≠ ⊥ ∧
      ∀ i j, IdealClears ((D^2 * E)^(rows*window+2)) (endpoint i j) := by
  intro ops endpoint D
  have hD : D ≠ ⊥ := natCast_span_ne_bot (by positivity : 0 < (2 : ℕ)^bits)
  refine ⟨pow_ne_zero _ (mul_ne_zero (pow_ne_zero 2 hD) hE), ?_⟩
  have hop : ∀ t a b, IdealClears (D^2 * E) (ops t a b) := by
    intro t a b
    exact Q484.Smooth.stationDen (waveIndices y) (w t) (fun k => source t (index t k))
      (offset t) (fun k _ => hw t k) (hsource t) (hoff t) a b
  have hle : D^2 * E ≤ D := by
    rw [pow_two]
    exact Ideal.mul_le_left.trans Ideal.mul_le_left
  exact sliceMatrix_clear ops word out input (D^2 * E) (rows*window)
    (fun v => (word_length v).le) hop (fun a b => (hout a b).restrict hle)
    (fun a b => (hi a b).restrict hle)

end Q484.Quant
