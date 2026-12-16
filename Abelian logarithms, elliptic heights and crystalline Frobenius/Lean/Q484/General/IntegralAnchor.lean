import Q484.Stopping.Detect

namespace Q484.General
open MvPolynomial

variable {ι F : Type*} [Finite ι] [Field F]

theorem integral_anchor (f : MvPolynomial ι ℂ) (hf : f ≠ 0) :
    ∃ a : ι → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 := by
  obtain ⟨s, _, detect⟩ := Q484.Stopping.finite_integral_tests (1 : MvPolynomial ι ℂ)
    one_ne_zero f.totalDegree
  by_contra! h
  exact hf (detect f le_rfl fun a _ => h a)

theorem integral_anchor_map (σ : F →+* ℂ) (f : MvPolynomial ι F) (hf : f ≠ 0) :
    ∃ a : ι → ℤ, aeval (fun i => (a i : ℂ)) (MvPolynomial.map σ f) ≠ 0 :=
  integral_anchor _ fun h => hf (MvPolynomial.map_injective σ σ.injective
    (h.trans (map_zero _).symm))

end Q484.General
