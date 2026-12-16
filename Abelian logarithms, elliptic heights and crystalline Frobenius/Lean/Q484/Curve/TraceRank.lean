import Q484.Curve.Cyclic
import Q484.Curve.Descent
import Q484.Curve.Units

namespace Q484.Curve

open Module Function

/-- Reduction of the first Kummer coordinate modulo four detects the two
classes. The reduction implication is needed only for the four possible
inputs, after removal of the square factor in the second point. -/
theorem firstCoordinatesInjective {R U : Type*} [CommRing R]
    [AddCommGroup U] [Module (ZMod 2) U]
    (t : R) (ht : t^5 = t^3 + 1) (h4 : (4 : R) = 0) (h2 : (2 : R) ≠ 0)
    (red : ∀ x z : R, x * z = 1 → ∃ y, x^31 = 1 + 2 * y)
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] U)
    (reduce : ∀ a b : ZMod 2, coord (a,b) = 0 →
      IsSquare (t ^ a.val * (t - 1) ^ b.val)) :
    Injective coord := by
  obtain ⟨h₁,h₂,h₃⟩ := theta_square_independence t ht h4 h2 red
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨a,b⟩ h
  have hab := reduce a b h
  change (a,b) = 0
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hv : (1 : ZMod 2).val = 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (h₂ (by simpa [hv] using hab)).elim
  · exact (h₁ (by simpa [hv] using hab)).elim
  · exact (h₃ (by simpa [hv] using hab)).elim

/-- §12, split descent. The arithmetic data are the localization of the two
points, the compatible Kummer maps on both trace kernels, the norm on the
global square classes and the action of a local Galois generator. -/
theorem traceRankTwo {G S U L D : Type*}
    [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
    [AddCommGroup S] [Module (ZMod 2) S] [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    (norm : S →ₗ[ZMod 2] U) (htotal : finrank (ZMod 2) S ≤ 4)
    (hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm))
    (points : D →ₗ[ZMod 2] G) (first second : G →ₗ[ZMod 2] LinearMap.ker norm)
    (atTwo : G →ₗ[ZMod 2] L) (loc : LinearMap.ker norm →ₗ[ZMod 2] U)
    (fstLocal sndLocal : L →ₗ[ZMod 2] U)
    (hd : finrank (ZMod 2) D = 2)
    (hind : Injective (loc.comp (first.comp points)))
    (hpair : Injective (first.prod second))
    (hf : ∀ x, fstLocal (atTwo x) = loc (first x))
    (hs : ∀ x, sndLocal (atTwo x) = loc (second x))
    (dim : finrank (ZMod 2) L = 4) (T : L →ₗ[ZMod 2] L)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (action : U →ₗ[ZMod 2] U) (equiv : ∀ x, fstLocal (T x) = action (fstLocal x)) :
    finrank (ZMod 2) G = 2 := by
  apply traceKernel_dimension points first second atTwo loc fstLocal sndLocal hd
    (normKernel_bound norm htotal hr) hind hpair hf hs
  apply cyclicProjectionInjective dim T trace fstLocal
  intro x hx
  rw [equiv, hx, map_zero]

end Q484.Curve
