import Q473Plus.Volume.ClopenCut

namespace Q473Plus.Volume.Cartier

open scoped Classical

/-- A component through the centre may be identified by any one sheet
of its local lattice chart. Distinct components of the same boundary
coordinate do not meet. -/
theorem branch_center_equation {X K R S ι : Type} [CommRing R] [CommRing S]
    {ray : Ray} {ε : ℚ} {m : ℕ}
    (C : ToricPatch ray m ε S) (D : BranchData ray ε ι)
    (f : R →+* S) (y : R) (p : Prop) (x : X)
    (supp : K → Set X) (period : K → ℕ) (k : K)
    (hx : x ∈ supp k) (unique : ∀ l, x ∈ supp l → l = k)
    (sheet : (Fin D.rank → ℤ) ⧸ D.L)
    (hperiod : period k = Function.minimalPeriod
      (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) sheet)
    (inside : p ↔ x ∈ ⋃ l ∈ {l | MarkedIndex D.s ((ε * ray.length : ℚ) : ℝ)
      (period l)}, supp l)
    (base : Associated (f y) C.extracted) :
    Associated (f (cutEquation p y)) (if D.selected then C.extracted else 1) := by
  refine cut_pullback f p D.selected ?_ y C.extracted base
  rw [inside]
  have hk : MarkedIndex D.s ((ε * ray.length : ℚ) : ℝ) (period k) ↔ D.selected := by
    unfold BranchData.selected
    rw [hperiod, ray_translation_period, ray_translation_period]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
    obtain ⟨hl', hlx⟩ := Set.mem_iUnion.mp hl
    obtain rfl := unique l hlx
    exact hk.mp hl'
  · intro h
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk.mpr h, hx⟩⟩

end Q473Plus.Volume.Cartier
