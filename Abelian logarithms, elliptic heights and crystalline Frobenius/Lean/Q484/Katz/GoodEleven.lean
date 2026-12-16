import Q484.Katz.Geometric
import Q484.Katz.IntegralEleven

namespace Q484.Katz

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem goodEleven (z : ℤ_[11]) :
    potentialGood (shortCurve (algebraMap ℚ_[11] (PadicComplex 11)
      (7 + 11 * (z : ℚ_[11])))) := by
  let f := algebraMap ℚ_[11] (PadicComplex 11)
  have h₂ (j : ℚ_[11]) : shortG₂ (f j) = f (shortG₂ j) := by
    simp only [shortG₂, map_div₀, map_mul, map_sub, map_ofNat]
  have h₃ (j : ℚ_[11]) : shortG₃ (f j) = f (shortG₃ j) := by
    simp only [shortG₃, map_div₀, map_sub, map_ofNat]
  have hd (j : ℚ_[11]) : shortDisc (f j) = f (shortDisc j) := by
    simp only [shortDisc, h₂, h₃, map_sub, map_pow, map_mul, map_ofNat]
  have hn (x : ℚ_[11]) : ‖f x‖ = ‖x‖ := norm_algebraMap' _ x
  have h₄ : ‖(4 : PadicComplex 11)‖ = 1 := by
    have h : ‖((4 : ℕ) : ℚ_[11])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
    have hh := hn 4
    rw [map_ofNat] at hh
    exact hh.trans h
  change potentialGood (shortCurve (f (7 + 11 * (z : ℚ_[11]))))
  refine ⟨1, ?_⟩
  rw [one_smul, shortCurve_delta, hd, ← integralDisc_coe, hn, PadicInt.norm_coe,
    PadicInt.isUnit_iff.mp (integralDisc_isUnit z)]
  simp only [shortCurve, norm_zero, norm_div, norm_neg, h₄, div_one, h₂, h₃,
    ← integralG₂_coe, ← integralG₃_coe, hn, PadicInt.norm_coe,
    PadicInt.isUnit_iff.mp (integralG₂_isUnit z), PadicInt.isUnit_iff.mp (integralG₃_isUnit z),
    zero_le_one, le_refl, and_self]

theorem goodElevenOfMem {j : ℚ_[11]} (hj : ∃ z : ℤ_[11], j = 7 + 11 * (z : ℚ_[11])) :
    potentialGood (shortCurve (algebraMap ℚ_[11] (PadicComplex 11) j)) := by
  obtain ⟨z,rfl⟩ := hj
  exact goodEleven z

end Q484.Katz
