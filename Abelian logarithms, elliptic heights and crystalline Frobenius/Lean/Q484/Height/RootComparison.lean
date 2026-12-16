import Mathlib

namespace Q484.Height

variable {L : Type*} [Field L] [Algebra L ℂ] (N : ℕ) (ζ : Lˣ)
    (hζ : algebraMap L ℂ (ζ : L) = Complex.exp (2 * Real.pi * Complex.I / N))

include hζ

theorem complexRoot_primitive (hn : N ≠ 0) : IsPrimitiveRoot ζ N := by
  have h : IsPrimitiveRoot (ζ : L) N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) _
      (algebraMap L ℂ).injective
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp N hn
  apply IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom L) _
    (fun _ _ hxy => Units.ext hxy)
  exact h

theorem complexRoot_descend (u : Lˣ) (m : ℤ)
    (hu : algebraMap L ℂ (u : L) = Complex.exp (2 * Real.pi * Complex.I / N) ^ m) :
    u = ζ ^ m := by
  apply Units.ext
  apply (algebraMap L ℂ).injective
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hζ, hu]

theorem complexRoot_descend_exp (u : Lˣ) (m : ℤ)
    (hu : algebraMap L ℂ (u : L) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / N)) :
    u = ζ ^ m := by
  apply complexRoot_descend N ζ hζ u m
  rw [hu, ← Complex.exp_int_mul]
  congr 1
  ring

end Q484.Height
