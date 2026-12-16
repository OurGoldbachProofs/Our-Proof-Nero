import Q484.Arch.Translation
import Q484.Arch.Localization

namespace Q484.Arch

open Matrix

/-- Localization in a finite character algebra. Here coord is the
coefficient map in the original jet basis. Character inversion supplies
the left inverse U of the matrix V of character columns. -/
theorem character_localization {α A : Type*} [Fintype α] [DecidableEq α]
    [CommRing A] [Algebra ℂ A] {d N L R m H q : ℕ}
    (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H)
    (χ : (Fin d → ℤ) → A) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (coord : A →ₗ[ℂ] ((α × (Fin d → Fin N)) → ℂ))
    (G F U V : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ)
    (hinv : U * V = 1)
    (hv : ∀ x, (fun y => V y x) = coord (χ (frequency ν x)))
    (hf : ∀ a, F *ᵥ coord a =
      coord ((∑ u ∈ retainedModes d L, c u • χ u) * a))
    (bad : Finset (α × (Fin d → Fin N)))
    (hbad : bad.card * R ^ 40 ≤ Fintype.card (α × (Fin d → Fin N)))
    (hgood : ∀ x ∉ bad, ∀ y, ‖G y x - F y x‖ ≤ (1 / 2 : ℝ) ^ q) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α × (Fin d → Fin N))
    let n := Fintype.card (α × (Fin d → Fin N))
    ∃ E B C : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ,
      U * (G - E) * V = B + C ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      C.rank * R ^ 40 ≤ (2 * d + 1) * n ∧
      ‖T E‖ ≤ n * (1 / 2 : ℝ) ^ q ∧
      ‖T B‖ ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H ∧
      ‖T C‖ ≤ ‖T U‖ * (‖T G‖ + n * (1 / 2 : ℝ) ^ q) * ‖T V‖ +
        (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  apply chart_localization ν hν hl hr hn hm c hc G F U V bad hbad hgood
  intro x hx y
  exact character_translation (frequency ν) (frequency_injective ν hν) χ hχ coord
    (retainedModes d L) c U V F hinv hv hf x (interior_shift ν hl hr hn x hx) y

end Q484.Arch
