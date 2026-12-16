import Q484.Curve.CyclicParameters
import Q484.Geometry.DenseMultiple

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped Classical CategoryTheory.MonObj

variable {k E ρ : Type} [Field k] [Fintype ρ]
  [NontriviallyNormedField E] [CharZero E] [Algebra k E]

/-- The transition map need only agree along the contracting orbit.
The differential is taken in regular parameters, before passing to logs. -/
theorem tangent_log_image (p : ℕ) (hp : 0 < p) (hc : ‖(p : E)‖ < 1)
    (A B : AbelianVariety k) {d : ℕ}
    (C : A.parameters ρ) (D : B.parameters (Fin d))
    (L : A.points →+ (ρ → E)) (l : B.points →+ (Fin d → E))
    (hL : A.normalizedLog p C L) (hl : B.normalizedLog p D l)
    (f : B.points →+ A.points) (x : B.points)
    (T : (Fin d → E) →L[E] (ρ → E))
    (H : (Fin d → E) → (ρ → E)) (hH : HasFDerivAt H T 0) (hz : H 0 = 0)
    (n : ℕ) (hn : 0 < n)
    (v : Fin d → E) (curves : ∀ m : ℕ, 0 < m → ∃ u : E → (Fin d → E),
      u 0 = 0 ∧ HasDerivAt u ((m*n) • v) 0 ∧
      ∀ᶠ a : ℕ in atTop,
        u ((p : E)^a) = B.parameterValues D ((p^a) • ((m*n) • x)) ∧
        H (u ((p : E)^a)) = A.parameterValues C (f ((p^a) • ((m*n) • x)))) :
    L (f x) = T (l x) := by
  have e : l x = v := by
    apply parameterLimit_unique (K := E) p _ _ (hl _)
    refine parameterLimit_of_curve p hp hc _ _ _ n hn ?_
    intro m hm
    obtain ⟨u, h0, hu, he⟩ := curves m hm
    exact ⟨u, h0, hu, he.mono (fun _ h => h.1)⟩
  rw [e]
  apply parameterLimit_unique (K := E) p _ _ (hL _)
  refine parameterLimit_of_curve p hp hc _ _ _ n hn ?_
  intro m hm
  obtain ⟨u, h0, hu, he⟩ := curves m hm

  refine ⟨H ∘ u, by simp [h0, hz], ?_, ?_⟩
  · have h := hH
    rw [← h0] at h
    simpa only [map_nsmul] using h.comp_hasDerivAt (0 : E) hu
  · filter_upwards [he] with a ha
    simpa only [Function.comp_apply, map_nsmul] using ha.2

end Q484.Curve

