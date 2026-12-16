import Q484.Spectral.LatticeLocalValue

namespace Q484.Spectral

variable {r R : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

theorem latticeCellMatrix_integer (x : cellRows c) (y : ∀ a, ZMod (P a).m) :
    ∃ a : ℤ, latticeCellMatrix c x y = (a : ℂ) := by
  simp only [latticeCellMatrix, prod_portGate]
  unfold portGate
  split
  · exact ⟨1, (Int.cast_one).symm⟩
  · exact ⟨0, (Int.cast_zero).symm⟩

/-- The integral copy tensor and the large multiple contribute no new
denominator when the low dyadic part is removed. -/
theorem latticeErrorDigits (b q : ℕ) (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    ∀ x y, ∃ a : ℤ, E x y = (a : ℝ) / 2 ^ b := by
  intro x y
  obtain ⟨u, hu⟩ := latticeCellMatrix_integer c x y
  obtain ⟨z, hz⟩ := hZ x y
  obtain ⟨t, ht⟩ := hG x y
  have h : E x y + (Z x y + G x y) = (u : ℝ) := by
    apply Complex.ofReal_injective
    rw [← split x y, hu, Complex.ofReal_intCast]
  refine ⟨(u - 2 ^ q * t) * 2 ^ b - z, ?_⟩
  rw [hz, ht] at h
  rw [eq_sub_of_add_eq h]
  push_cast
  field_simp
  <;> ring

end Q484.Spectral
