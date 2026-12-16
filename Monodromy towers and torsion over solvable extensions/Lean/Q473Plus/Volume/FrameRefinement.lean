import Q473Plus.Volume.RationalFrames

namespace Q473Plus.Volume.Cartier

variable {I J K : Type} [Field K] [Algebra ℂ K]

/-- Two descriptions of regular sections agree whenever their local
regular lattices refine each other inside the generic fibre. -/
theorem regular_lattices_eq (U : I → Submodule ℂ K) (V : J → Submodule ℂ K)
    (f : ∀ j, ∃ i, U i ≤ V j) (g : ∀ i, ∃ j, V j ≤ U i) :
    (⨅ i, U i) = ⨅ j, V j := by
  apply le_antisymm
  · apply le_iInf
    intro j
    obtain ⟨i, h⟩ := f j
    exact (iInf_le U i).trans h
  · apply le_iInf
    intro i
    obtain ⟨j, h⟩ := g i
    exact (iInf_le V j).trans h

theorem regular_lattice_restrict {R T : Type} [CommRing R] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ T] (u : R →ₐ[ℂ] K) (v : T →ₐ[ℂ] K)
    (a b : Kˣ) (f : R →ₐ[ℂ] T) (h : ∀ x, v (f x) = u x)
    (w : T) (hw : (↑b : K) * v w = ↑a) :
    LinearMap.range ((↑a : K) • u.toLinearMap) ≤
      LinearMap.range ((↑b : K) • v.toLinearMap) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨w * f x, ?_⟩
  change (↑b : K) * v (w * f x) = ↑a * u x
  rw [map_mul, h, ← mul_assoc, hw]

/-- A rational function regular on a principal cover belongs to the
affine coordinate ring. Different opens may use different powers. -/
theorem principal_cover_regular {R : Type} [CommRing R] (u : R →+* K)
    (z : K) (t : J → R) (cover : Ideal.span (Set.range t) = ⊤)
    (localize : ∀ j, ∃ n : ℕ, ∃ y : R, u (t j) ^ n * z = u y) :
    ∃ y : R, z = u y := by
  let D : Ideal R :=
    { carrier := {r | ∃ y : R, u r * z = u y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s+t, by rw [map_add, add_mul, hs, ht, map_add]⟩
      smul_mem' := by
        rintro x y ⟨s, hs⟩
        exact ⟨x*s, by rw [smul_eq_mul, map_mul, mul_assoc, hs, map_mul]⟩ }
  have h : Ideal.span (Set.range t) ≤ D.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨n, y, hy⟩ := localize j
    exact ⟨n, y, by rw [map_pow, hy]⟩
  rw [cover] at h
  obtain ⟨n, hn⟩ := show (1 : R) ∈ D.radical from h trivial
  rw [one_pow] at hn
  obtain ⟨y, hy⟩ := hn
  exact ⟨y, by simpa using hy⟩

end Q473Plus.Volume.Cartier
