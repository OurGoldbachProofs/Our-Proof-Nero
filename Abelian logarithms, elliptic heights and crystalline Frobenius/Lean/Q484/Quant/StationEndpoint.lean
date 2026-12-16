import Q484.Quant.StationDen
import Q484.Smooth.Principal
import Q484.Smooth.StationDen
import Q484.Smooth.WaveTransfer
import Q484.Tensor.SliceSelect

namespace Q484.Quant
open NumberField Q484.Tensor Q484.Smooth
open scoped Classical NumberField

variable {F State : Type} [Field F] [NumberField F] [Fintype State] [DecidableEq State]
  {height rows sizeN window : ℕ}

/-- Only source entries at sampled indices require a common denominator. -/
theorem stationEndpointIntegral (y : ℝ) (bits z : ℕ)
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
      IsIntegral ℤ ((2 : F)^z * source t (index t k) i j)) :
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    ∀ i j, IsIntegral ℤ ((2 : F)^((2*bits+z)*(rows*window+2)) * endpoint i j) := by
  intro ops endpoint i j
  let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
  let E := Ideal.span {(↑((2 : ℕ)^z) : 𝓞 F)}
  have hs : ∀ t k, k ∈ waveIndices y → ∀ a b,
      IdealClears E (source t (index t k) a b) := by
    intro t k hk a b
    apply idealClears_natCast (d := (2 : ℕ)^z)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hsource t k hk a b
  have hop : ∀ t a b, IdealClears (D^2 * E) (ops t a b) := by
    intro t a b
    exact Q484.Smooth.stationDen (waveIndices y) (w t) (fun k => source t (index t k))
      (offset t) (fun k _ => hw t k) (hs t) (hoff t) a b
  have hle : D^2 * E ≤ D := by
    rw [pow_two]
    exact Ideal.mul_le_left.trans Ideal.mul_le_left
  have hc := sliceMatrix_clear ops word out input (D^2 * E) (rows*window)
    (fun v => (word_length v).le) hop (fun a b => (hout a b).restrict hle)
    (fun a b => (hi a b).restrict hle) i j
  have hm : (2 : 𝓞 F)^(2*bits+z) ∈ D^2 * E := by
    rw [pow_add, Nat.mul_comm 2 bits, pow_mul]
    apply Ideal.mul_mem_mul
    · apply Ideal.pow_mem_pow
      simp only [D, Nat.cast_pow, Nat.cast_ofNat]
      exact Ideal.mem_span_singleton_self _
    · simp only [E, Nat.cast_pow, Nat.cast_ofNat]
      exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := hc _ (Ideal.pow_mem_pow hm (rows*window+2))
  rw [← pow_mul, map_pow, map_ofNat] at hu
  change IsIntegral ℤ ((2 : F)^((2*bits+z)*(rows*window+2)) * sliceMatrix ops word out input i j)
  rw [hu]
  exact u.property

end Q484.Quant
