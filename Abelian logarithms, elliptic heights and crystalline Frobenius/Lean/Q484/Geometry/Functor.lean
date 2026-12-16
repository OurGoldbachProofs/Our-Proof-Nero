import Q484.Geometry.Log

namespace Q484.Geometry

variable {G H V W : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]

/-- A local identity on any sufficiently small subgroup determines the
global identity, even when the two logarithms use different charts. -/
theorem log_natural_of_local (L : G →+ V) (M : H →+ W)
    (f : G →+ H) (T : V →ₗ[ℚ] W) (U : AddSubgroup G)
    (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (h : ∀ x ∈ U, M (f x) = T (L x)) (x : G) :
    M (f x) = T (L x) := by
  obtain ⟨n, hn, hu⟩ := cover x
  have he := h _ hu
  rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul] at he
  have hz : n • (M (f x) - T (L x)) = 0 := by
    rw [smul_sub, he, sub_self]
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr hn.ne'))

/-- Local compatibility of chart logarithms with the differential implies
functoriality of their canonical global extensions. -/
theorem globalLog_natural (U : AddSubgroup G) (S : AddSubgroup H)
    (l : U →+ V) (m : S →+ W)
    (hu : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (hs : ∀ y : H, ∃ n : ℕ, 0 < n ∧ n • y ∈ S)
    (f : G →+ H) (T : V →ₗ[ℚ] W)
    (hf : ∀ x : U, f x ∈ S)
    (h : ∀ x : U, m ⟨f x, hf x⟩ = T (l x)) (x : G) :
    globalLog S m hs (f x) = T (globalLog U l hu x) := by
  refine log_natural_of_local _ _ f T U hu ?_ x
  intro y hy
  exact (globalLog_apply_subgroup S m hs ⟨f y, hf ⟨y, hy⟩⟩).trans
    ((h ⟨y, hy⟩).trans (congrArg T
      (globalLog_apply_subgroup U l hu ⟨y, hy⟩).symm))

end Q484.Geometry
