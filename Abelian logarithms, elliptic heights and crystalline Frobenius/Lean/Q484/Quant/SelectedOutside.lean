import Q484.Quant.LocalStationRead
import Q484.Readout.ShiftIdeal
import Q484.Spectral.Trace

namespace Q484.Quant
open NumberField Q484.Readout Q484.Spectral Q484.Smooth Q484.Criterion
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem localShiftProduct {J : Type} {q : ℕ} {R : Subring F}
    {M : Ideal (RingOfIntegers F)} {T : J → F} {ξ : F}
    (loc : ∀ z u : RingOfIntegers F, u ∉ M →
      algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R)
    (h : ∃ b : RingOfIntegers F, b ∉ M ∧
      algebraMap (RingOfIntegers F) F b * ξ ∈ shiftIdeal q T) (j : J) :
    localMultiple (2 ^ q) (R : Set F) (ξ * T j) := by
  obtain ⟨b, hb, ht⟩ := h
  obtain ⟨z, hz⟩ := (mem_shiftIdeal q T _).mp ht j
  have hb0 : b ≠ 0 := fun e => hb (e.symm ▸ M.zero_mem)
  have hb' : algebraMap (RingOfIntegers F) F b ≠ 0 :=
    (IsFractionRing.injective (RingOfIntegers F) F).ne hb0
  refine ⟨_, loc z b hb, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hb', ← hz]
  ring

theorem selected_outside {height rows sizeN window : ℕ} (q copies : ℕ)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (places : Finset (Ideal (RingOfIntegers F)))
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F) (ξ : F)
    (loc : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ M → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R M)
    (hξ : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ places →
      ∃ b : RingOfIntegers F, b ∉ M ∧ algebraMap (RingOfIntegers F) F b * ξ ∈
        shiftIdeal q (stationTensor copies endpoint)) :
    ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (R M : Set F) (ξ * stationTensor copies endpoint j) :=
  fun M hm hs j => localShiftProduct (loc M hm) (hξ M hm hs) j

end Q484.Quant
