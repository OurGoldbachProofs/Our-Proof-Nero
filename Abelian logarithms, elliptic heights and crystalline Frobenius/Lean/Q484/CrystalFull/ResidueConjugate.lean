import Q484.CrystalFull.ResidueDenominator
import Q484.CrystalFull.ResidueCenter

namespace Q484.CrystalFull
open IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

private theorem maps_integral_valuation (V W : ValuationSubring K) (g : K ≃ₐ[ℚ] K)
    (h : ∀ a : integralClosure ℤ K, g a.val ∈ W.nonunits → a.val ∈ V.nonunits)
    (x : K) (hx : x ∈ V) : g x ∈ W := by
  by_cases hn : x = 0
  · rw [hn,map_zero]
    exact W.zero_mem
  obtain ⟨y,hy,hxy⟩ := valuation_denominator V x hx hn
  have hgy : g y.val ∉ W.nonunits := fun h' => hy ((center_nonunits V y).mpr (h y h'))
  rw [ValuationSubring.mem_nonunits_iff_or, not_or,not_not] at hgy
  have hm : IsIntegral ℤ (g (x*y.val)) :=
    (show IsIntegral ℤ (x*y.val) from hxy).map (g.toAlgHom.restrictScalars ℤ)
  have hw : g (x*y.val) ∈ W := (integral_in_valuation W ⟨_,hm⟩).property
  rw [map_mul] at hw
  simpa [mul_assoc,hgy.1] using W.toSubring.mul_mem hw hgy.2

theorem valuation_of_center_conjugate (V W : ValuationSubring K) (g : K ≃ₐ[ℚ] K)
    (hg : ∀ x : integralClosure ℤ K,
      x ∈ valuation_center V ↔ ∃ y : integralClosure ℤ K, g x.val = y.val ∧ y ∈ valuation_center W) :
    ∀ x : K, x ∈ V ↔ g x ∈ W := by
  refine fun x => ⟨maps_integral_valuation V W g ?_ x,fun hx => ?_⟩
  · intro a ha
    have hi : IsIntegral ℤ (g a.val) :=
      (show IsIntegral ℤ a.val from a.property).map (g.toAlgHom.restrictScalars ℤ)
    exact (center_nonunits V a).mp ((hg a).mpr
      ⟨⟨_,hi⟩,rfl,(center_nonunits W ⟨_,hi⟩).mpr ha⟩)
  · rw [← g.symm_apply_apply x]
    refine maps_integral_valuation W V g.symm ?_ (g x) hx
    intro b hb
    have hi : IsIntegral ℤ (g.symm b.val) :=
      (show IsIntegral ℤ b.val from b.property).map (g.symm.toAlgHom.restrictScalars ℤ)
    obtain ⟨y,hy,hyW⟩ := (hg ⟨_,hi⟩).mp ((center_nonunits V ⟨_,hi⟩).mpr hb)
    change g (g.symm b.val) = y.val at hy
    rw [g.apply_symm_apply] at hy
    rw [hy]
    exact (center_nonunits W y).mp hyW

/-- Any two valuations of an algebraic Galois extension of the rationals
with the same residue characteristic are conjugate. -/
theorem valuation_conjugate [IsGalois ℚ K] (V W : ValuationSubring K) (p : ℕ)
    [CharP (ResidueField V) p] [CharP (ResidueField W) p] :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : K, x ∈ V ↔ g x ∈ W := by
  obtain ⟨g,hg⟩ := integral_center_conjugate (valuation_center V) (valuation_center W)
    (center_below V W p)
  exact ⟨g,valuation_of_center_conjugate V W g hg⟩

end Q484.CrystalFull
