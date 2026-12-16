import Q473Plus.Volume.FrameRefinement

namespace Q473Plus.Volume.Cartier

/-- A principal refinement with arbitrary regular units on each refined
chart does not change the rational section space. -/
theorem principal_refinement {R K J : Type} [CommRing R] [Field K]
    [Algebra ℂ R] [Algebra ℂ K] (u : R →ₐ[ℂ] K)
    (a : Kˣ) (t : J → R) (cover : Ideal.span (Set.range t) = ⊤)
    {T : J → Type} [∀ j, CommRing (T j)] [∀ j, Algebra ℂ (T j)]
    (v : ∀ j, T j →ₐ[ℂ] K) (f : ∀ j, R →ₐ[ℂ] T j)
    (h : ∀ j x, v j (f j x) = u x)
    (frac : ∀ j y, ∃ n : ℕ, ∃ x, f j (t j) ^ n * y = f j x)
    (b : J → Kˣ) (w : ∀ j, (T j)ˣ)
    (hw : ∀ j, (↑(b j) : K) * v j (w j) = ↑a) :
    LinearMap.range ((↑a : K) • u.toLinearMap) =
      ⨅ j, LinearMap.range ((↑(b j) : K) • (v j).toLinearMap) := by
  refine le_antisymm (le_iInf fun j =>
    regular_lattice_restrict u (v j) a (b j) (f j) (h j) (w j) (hw j)) ?_
  intro z hz
  have localize (j : J) : ∃ n : ℕ, ∃ x : R, u (t j) ^ n * (z / ↑a) = u x := by
    obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).mp hz j
    change (↑(b j) : K) * v j y = z at hy
    have he : z / ↑a = v j (↑((w j)⁻¹) * y) := by
      apply (div_eq_iff a.ne_zero).mpr
      rw [← hy, ← hw j, map_mul]
      calc
        _ = ↑(b j) * v j y * v j ((↑((w j)⁻¹) : T j) * ↑(w j)) := by
          rw [Units.inv_mul, map_one, mul_one]
        _ = _ := by rw [map_mul]; ring
    obtain ⟨n, x, hx⟩ := frac j (↑((w j)⁻¹) * y)
    refine ⟨n, x, ?_⟩
    rw [he, ← h j (t j), ← map_pow, ← map_mul, hx, h]
  obtain ⟨x, hx⟩ := principal_cover_regular u.toRingHom (z / ↑a) t cover localize
  refine ⟨x, ?_⟩
  change (↑a : K) * u x = z
  exact (mul_comm _ _).trans ((div_eq_iff a.ne_zero).mp hx).symm

end Q473Plus.Volume.Cartier
