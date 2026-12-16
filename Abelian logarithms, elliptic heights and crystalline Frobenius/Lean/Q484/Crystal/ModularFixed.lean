import Q484.Crystal.Weierstrass

namespace Q484.Crystal
open PowerSeries
open scoped nonZeroDivisors

/-- Two projections of the correspondence on a local affine chart.
Equality after passage to the completed local ring would imply equality
on the entire function field, by clearing a denominator. -/
theorem distinct_modular_branches {R L M k : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Field M] [Field k]
    (left right : L →+* M) (hne : left ≠ right)
    (ι : PowerSeries k →+* M) (chart : R →+* PowerSeries k)
    (t : PowerSeries k)
    (hl : ∀ a, left (algebraMap R L a) = ι (chart a))
    (hr : ∀ a, right (algebraMap R L a) = ι ((chart a).subst t)) :
    t ≠ X := by
  intro ht
  have he : ∀ a, left (algebraMap R L a) = right (algebraMap R L a) := by
    intro a
    rw [hl, hr, ht, PowerSeries.X_subst]
  apply hne
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ x
  change x * algebraMap R L (b : R) = algebraMap R L a at hab
  have hne' : left (algebraMap R L (b : R)) ≠ 0 :=
    (IsLocalization.map_units L b).map left |>.ne_zero
  apply mul_right_cancel₀ hne'
  rw [← map_mul, hab, he, he, ← map_mul, hab]

/-- Specialization cannot carry an integer endomorphism to a
non-scalar translate of a nonscalar endomorphism. -/
theorem nonscalar_forces_distinct {R S T : Type*} [Ring R] [Ring S]
    (specialize : R →+* S) (scalar : ∀ x : R, ∃ n : ℤ, x = n)
    (α : S) (hα : ∀ n : ℤ, α ≠ n) (m : ℤ)
    (l r : T) (lift : l = r → ∃ x : R, specialize x = α + (m : S)) :
    l ≠ r := by
  intro he
  obtain ⟨x, hx⟩ := lift he
  obtain ⟨n, rfl⟩ := scalar x
  apply hα (n - m)
  rw [map_intCast] at hx
  rw [Int.cast_sub, hx]; abel

variable {A F K : Type*} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]

theorem modular_fixed_point {R L M : Type*} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [Field M]
    (i : A →+* F)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, IsLocalRing.residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (s : PowerSeries A) (hzero : IsLocalRing.residue A (constantCoeff s) = 0)
    (left right : L →+* M) (hne : left ≠ right)
    (ι : PowerSeries (IsLocalRing.ResidueField A) →+* M)
    (chart : R →+* PowerSeries (IsLocalRing.ResidueField A))
    (hl : ∀ a, left (algebraMap R L a) = ι (chart a))
    (hright : ∀ a, right (algebraMap R L a) =
      ι ((chart a).subst (s.map (IsLocalRing.residue A)))) :
    ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  apply weierstrass_finite_fixed_point i ultra hb hr s
  · rw [map_sub, PowerSeries.map_X, sub_ne_zero]
    exact distinct_modular_branches left right hne ι chart _ hl hright
  · rw [coeff_map, coeff_zero_eq_constantCoeff, map_sub, constantCoeff_X, sub_zero]
    exact hzero

end Q484.Crystal
