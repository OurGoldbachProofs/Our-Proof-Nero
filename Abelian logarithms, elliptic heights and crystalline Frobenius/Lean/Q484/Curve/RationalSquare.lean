import Q484.Curve.LocalSquare
import Q484.Curve.PointConclusion
import Q484.Curve.OddRestriction

namespace Q484.Curve
noncomputable section

theorem rationalSquareObstruction (u : ℚ_[2]ˣ)
    (hu : (u : ℚ_[2]) = -1 ∨ (u : ℚ_[2]) = 2 ∨ (u : ℚ_[2]) = -2) :
    (unitProjection ℚ_[2] u).toAdd ≠ 0 := by
  intro h
  have hs := unitProjection_kernel u h
  have bad : ∀ z : ZMod (2^2), z = -1 ∨ z = 2 ∨ z = -2 → ¬ IsSquare z := by
    intro z hz
    rintro ⟨y,rfl⟩
    exact (by decide : ∀ w : ZMod (2^2), ¬(w*w = -1 ∨ w*w = 2 ∨ w*w = -2)) y hz
  have aux (x : ℤ_[2]) (hx : algebraMap ℤ_[2] ℚ_[2] x = (u : ℚ_[2]))
      (hm : x = -1 ∨ x = 2 ∨ x = -2) : False := by
    rw [← hx] at hs
    apply bad _ _ (square_to_reduction (PadicInt.toZModPow 2) x hs)
    rcases hm with rfl | rfl | rfl <;> simp only [map_neg, map_one, map_ofNat] <;> simp
  rcases hu with he | he | he
  · exact aux (-1) (by rw [he]; norm_num) (by simp)
  · exact aux 2 (by rw [he, map_ofNat]) (by simp)
  · exact aux (-2) (by rw [he, map_neg, map_ofNat]) (by simp)

theorem rationalSquareIndependent (a b : ZMod 2)
    (h : a • (unitProjection ℚ_[2] (-1)).toAdd +
      b • (unitProjection ℚ_[2] (Units.mk0 2 (by norm_num))).toAdd = 0) :
    a = 0 ∧ b = 0 := by
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · simp only [zero_smul, one_smul, zero_add] at h
    exact False.elim (rationalSquareObstruction _ (Or.inr (Or.inl rfl)) h)
  · simp only [one_smul, zero_smul, add_zero] at h
    exact False.elim (rationalSquareObstruction _ (Or.inl rfl) h)
  · simp only [one_smul] at h
    exfalso
    apply rationalSquareObstruction ((-1) * Units.mk0 2 (by norm_num)) (by simp)
    rw [map_mul]
    exact h

theorem quinticSquareIndependent (F : Type*) [Field F] [Algebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] [CharZero F] (hd : Module.finrank ℚ_[2] F = 5)
    (a b : ZMod 2)
    (h : a • (unitProjection F (-1)).toAdd +
      b • (unitProjection F (Units.mk0 2 (by norm_num))).toAdd = 0) :
    a = 0 ∧ b = 0 := by
  apply rationalSquareIndependent a b
  apply twoAdicRestriction hd
  rw [map_add, map_smul, map_smul, map_zero, unitClassMap_mk, unitClassMap_mk]
  have neg : Units.map (algebraMap ℚ_[2] F).toMonoidHom (-1) = -1 := by
    apply Units.ext
    change algebraMap ℚ_[2] F (-1) = -1
    simp
  have two : Units.map (algebraMap ℚ_[2] F).toMonoidHom (Units.mk0 2 (by norm_num)) =
      Units.mk0 2 (by norm_num) := by
    apply Units.ext
    change algebraMap ℚ_[2] F 2 = 2
    rw [map_ofNat]
  rw [neg,two]
  exact h

end
end Q484.Curve
