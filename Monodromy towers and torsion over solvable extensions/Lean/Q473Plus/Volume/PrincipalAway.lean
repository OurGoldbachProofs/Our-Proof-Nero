import Q473Plus.Volume.PrincipalFrames

namespace Q473Plus.Volume.Cartier

/-- A principal refinement with arbitrary regular units on each refined
chart does not change the rational section space. -/
theorem principal_refinement_away {R K J : Type} [CommRing R] [Field K]
    [Algebra ℂ R] [Algebra ℂ K] (u : R →ₐ[ℂ] K)
    (a : Kˣ) (t : J → R) (cover : Ideal.span (Set.range t) = ⊤)
    {T : J → Type} [∀ j, CommRing (T j)] [∀ j, Algebra ℂ (T j)]
    (v : ∀ j, T j →ₐ[ℂ] K) (f : ∀ j, R →ₐ[ℂ] T j)
    (h : ∀ j x, v j (f j x) = u x)
    [∀ j, Algebra R (T j)] [∀ j, IsLocalization.Away (t j) (T j)]
    (hf : ∀ j x, f j x = algebraMap R (T j) x)
    (b : J → Kˣ) (w : ∀ j, (T j)ˣ)
    (hw : ∀ j, (↑(b j) : K) * v j (w j) = ↑a) :
    LinearMap.range ((↑a : K) • u.toLinearMap) =
      ⨅ j, LinearMap.range ((↑(b j) : K) • (v j).toLinearMap) := by
  refine principal_refinement u a t cover v f h ?_ b w hw
  intro j y
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (t j) y
  exact ⟨n, x, by rw [hf, hf, mul_comm, hx]⟩

end Q473Plus.Volume.Cartier

