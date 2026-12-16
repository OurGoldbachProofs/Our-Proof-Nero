import Mathlib

namespace Q484.Crystal

open Module Function

variable {K Γ : Type*} [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]

/-- Distinct values above one rational place persist under all finite
residue-field extensions. -/
theorem frobenius_power_nonscalar (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π) (m : ℕ) (hm : 0 < m) (q : ℚ) :
    π ^ m ≠ algebraMap ℚ K q := by
  intro h
  have he : v π ^ m = w π ^ m := by rw [← map_pow, ← map_pow, h, same]
  rcases lt_or_gt_of_ne sep with hlt | hgt
  · exact (pow_lt_pow_left₀ hlt zero_le hm.ne').ne he
  · exact (pow_lt_pow_left₀ hgt zero_le hm.ne').ne he.symm

/-- A nonscalar element generates a quadratic field. -/
theorem quadratic_adjoin_top {F E : Type*} [Field F] [Field E] [Algebra F E] (hk : finrank F E = 2) (x : E)
    (hx : ∀ q : F, x ≠ algebraMap F E q) :
    IntermediateField.adjoin F ({x} : Set E) = ⊤ := by
  let : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by omega : 0 < finrank F E)
  let L := IntermediateField.adjoin F ({x} : Set E)
  have mem : x ∈ L := IntermediateField.subset_adjoin F _ (Set.mem_singleton x)
  have ne : finrank F L ≠ 1 := by
    intro h
    have he : finrank F F = finrank F L := (Module.finrank_self F).trans h.symm
    have surj : Surjective (Algebra.linearMap F L) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
        (algebraMap F L).injective
    obtain ⟨q,hq⟩ := surj ⟨x,mem⟩
    exact hx q (congrArg (fun z : L => (z : E)) hq.symm)
  have pos : 0 < finrank F L := Module.finrank_pos
  have inj : Injective L.val.toLinearMap := Subtype.val_injective
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have he : finrank F L = finrank F E := by omega
  have surj : Surjective L.val.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp inj
  apply top_unique
  intro y _
  obtain ⟨a,ha⟩ := surj y
  exact (show (a : E) = y from ha) ▸ a.property

theorem frobenius_power_generates (hk : finrank ℚ K = 2) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π) (m : ℕ) (hm : 0 < m) :
    IntermediateField.adjoin ℚ ({π ^ m} : Set K) = ⊤ :=
  quadratic_adjoin_top hk _ (frobenius_power_nonscalar v w same π sep m hm)

end Q484.Crystal
