import Q484.Height.RootComparison

namespace Q484.Height

variable (L : Type*) [Field L] [IsAlgClosed L] [Algebra L ℂ] (N : ℕ) (hn : N ≠ 0)

include hn in
theorem canonicalRoot_existsUnique :
    ∃! ζ : Lˣ, algebraMap L ℂ (ζ : L) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  letI : NeZero N := ⟨hn⟩
  letI : CharZero L := ⟨by
    intro a b hab
    have h := congrArg (algebraMap L ℂ) hab
    rw [map_natCast, map_natCast] at h
    exact_mod_cast h⟩
  letI : NeZero (N : L) := ⟨by exact_mod_cast hn⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  have h : IsPrimitiveRoot (algebraMap L ℂ w) N :=
    hw.map_of_injective (algebraMap L ℂ).injective
  obtain ⟨m, _, hm⟩ := h.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp N hn).pow_eq_one
  have he := (map_pow (algebraMap L ℂ) w m).trans hm
  have nz : w ^ m ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact Complex.exp_ne_zero _ he.symm
  refine ⟨Units.mk0 (w ^ m) nz, he, ?_⟩
  intro u hu
  exact Units.ext ((algebraMap L ℂ).injective (hu.trans he.symm))

noncomputable def canonicalRoot : Lˣ :=
  (canonicalRoot_existsUnique L N hn).exists.choose

theorem canonicalRoot_spec :
    algebraMap L ℂ (canonicalRoot L N hn : L) = Complex.exp (2 * Real.pi * Complex.I / N) :=
  (canonicalRoot_existsUnique L N hn).exists.choose_spec

theorem canonicalRoot_primitive : IsPrimitiveRoot (canonicalRoot L N hn) N :=
  complexRoot_primitive N _ (canonicalRoot_spec L N hn) hn

end Q484.Height
