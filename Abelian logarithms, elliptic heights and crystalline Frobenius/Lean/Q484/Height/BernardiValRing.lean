import Q484.Height.BernardiVal

namespace Q484.Height

variable (p : ℕ) [Fact p.Prime]

/-- The local subring of rationals integral at p. -/
noncomputable def bernardiValRing : ValuationSubring ℚ :=
  (AddValuation.toValuation (bernardiVal p)).valuationSubring

theorem bernardiValRing_mem (q : ℚ) :
    q ∈ bernardiValRing p ↔ 0 ≤ bernardiVal p q := Iff.rfl

noncomputable def bernardiValIncl : bernardiValRing p →+* ℚ :=
  (bernardiValRing p).toSubring.subtype

theorem bernardiValIncl_injective : Function.Injective (bernardiValIncl p) :=
  fun _ _ h => Subtype.ext h

theorem bernardiValRing_nonneg (r : bernardiValRing p) :
    0 ≤ bernardiVal p (bernardiValIncl p r) :=
  (bernardiValRing_mem p _).mp r.property

theorem bernardiValRing_units (r : bernardiValRing p) (hr : IsUnit r) :
    bernardiVal p (bernardiValIncl p r) = 0 := by
  obtain ⟨s,hs⟩ := hr.exists_right_inv
  apply le_antisymm _ (bernardiValRing_nonneg p r)
  calc
    _ ≤ bernardiVal p (bernardiValIncl p r) + bernardiVal p (bernardiValIncl p s) :=
      le_add_of_nonneg_right (bernardiValRing_nonneg p s)
    _ = 0 := by rw [← (bernardiVal p).map_mul, ← map_mul, hs, map_one, (bernardiVal p).map_one]

theorem bernardiValRing_range (q : ℚ) :
    (∃ r, bernardiValIncl p r = q) ↔ 0 ≤ bernardiVal p q := by
  constructor
  · rintro ⟨r,rfl⟩
    exact bernardiValRing_nonneg p r
  · exact fun h => ⟨⟨q, (bernardiValRing_mem p q).mpr h⟩, rfl⟩

theorem bernardiValRing_local : IsLocalRing (bernardiValRing p) := inferInstance

end Q484.Height
