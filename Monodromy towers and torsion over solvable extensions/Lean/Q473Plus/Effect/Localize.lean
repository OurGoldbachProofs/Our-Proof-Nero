import Mathlib

namespace Q473Plus.Effect.Swap

variable {I K L : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] [Field L]

/-- Inverting only the discriminant suffices, even before choosing a prime. -/
theorem gram_localize (G : Matrix I I ℤ)
    (h : G.det ≠ 0) {p : ℕ} [CharP L p] (hp : G.det.natAbs < p) :
    ∃ (embed : Localization.Away G.det →+* K)
      (_reduce : Localization.Away G.det →+* L)
      (B : Matrix I I (Localization.Away G.det)),
      Function.Injective embed ∧ B * (Int.castRingHom _).mapMatrix G = 1 := by
  have hK : IsUnit ((Int.castRingHom K) G.det) := by
    rw [isUnit_iff_ne_zero]
    change (G.det : K) ≠ 0
    exact_mod_cast h
  have hL : IsUnit ((Int.castRingHom L) G.det) := by
    rw [isUnit_iff_ne_zero]
    change (G.det : L) ≠ 0
    intro hz
    have hnat : (G.det.natAbs : L) = 0 := by
      rw [← Int.cast_natCast]
      rcases le_total 0 G.det with hh | hh
      · rw [Int.natAbs_of_nonneg hh, hz]
      · rw [← Int.natAbs_neg G.det, Int.natAbs_of_nonneg (neg_nonneg.mpr hh),
          Int.cast_neg, hz, neg_zero]
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h)
      ((CharP.cast_eq_zero_iff L p _).mp hnat))
  let f : Localization.Away G.det →+* K :=
    IsLocalization.Away.lift G.det hK
  let g : Localization.Away G.det →+* L :=
    IsLocalization.Away.lift G.det hL
  let M := (Int.castRingHom (Localization.Away G.det)).mapMatrix G
  have hu : IsUnit M.det := by
    unfold M
    rw [← RingHom.map_det]
    simpa using (IsLocalization.Away.algebraMap_isUnit G.det :
      IsUnit (algebraMap ℤ (Localization.Away G.det) G.det))
  refine ⟨f, g, M⁻¹, ?_, Matrix.nonsing_inv_mul M hu⟩
  intro x y he
  obtain ⟨⟨a, b⟩, heq⟩ := IsLocalization.surj (Submonoid.powers G.det) (x - y)
  change (x - y) * algebraMap ℤ _ b.val = algebraMap ℤ _ a at heq
  have ha : a = 0 := by
    have hz := congrArg f heq
    rw [map_mul, map_sub, he, sub_self, zero_mul] at hz
    have hc : f (algebraMap ℤ (Localization.Away G.det) a) = (a : K) := by
      simp
    rw [hc] at hz
    exact_mod_cast hz.symm
  rw [ha, map_zero] at heq
  exact sub_eq_zero.mp ((IsLocalization.map_units (Localization.Away G.det) b).mul_left_eq_zero.mp heq)

end Q473Plus.Effect.Swap
