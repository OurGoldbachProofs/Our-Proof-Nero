import Q484.Signed.SigmaRatNorm
import Q484.Height.BernardiSquare
import Q484.Height.BernardiCoordinates

namespace Q484.Signed
open Q484.Height

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]

theorem cm_rat_den_norm (x : ℚ) :
    max 1 ‖(x : K)‖ * ‖(x.den : K)‖ = 1 := by
  rcases lt_or_ge 1 ‖(x : K)‖ with hx | hx
  · rw [max_eq_right hx.le,mul_comm,sigma_rat_den_norm x hx]
  rw [max_eq_left hx,one_mul]
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one K _)
  by_contra! hlt
  have hd : 0 < ‖(x.den : K)‖ := norm_pos_iff.mpr (by exact_mod_cast x.den_ne_zero)
  have habs (z : ℤ) : ‖(z : K)‖ = ‖(z.natAbs : K)‖ := by
    cases z <;> simp
    rw [← neg_add_rev, norm_neg]
  rw [Rat.cast_def,norm_div,habs,Q484.Mixed.coprime_natCast_norm hlt x.reduced.symm] at hx
  have hh := (div_le_iff₀ hd).mp hx
  rw [one_mul] at hh
  exact hlt.not_ge hh

theorem cm_point_den_square (W : WeierstrassCurve.Affine ℤ)
    (P : (W.map (Int.castRingHom ℚ)).Point) :
    (bernardiX P).den = (Nat.sqrt (bernardiX P).den)^2 := by
  cases P with
  | zero => change (0 : ℚ).den = (Nat.sqrt (0 : ℚ).den)^2; norm_num
  | some x y h =>
    change x.den = (Nat.sqrt x.den)^2
    obtain ⟨d,_,ed⟩ := bernardi_square W h.1
    rw [ed,pow_two d,Nat.sqrt_eq,pow_two d]

theorem cm_point_den_norm (W : WeierstrassCurve.Affine ℤ)
    (P : (W.map (Int.castRingHom ℚ)).Point) :
    max 1 ‖(bernardiX P : K)‖ * ‖(Nat.sqrt (bernardiX P).den : K)‖^2 = 1 := by
  have h := cm_rat_den_norm (K := K) (bernardiX P)
  rw [cm_point_den_square W P,Nat.cast_pow,norm_pow] at h
  exact h

local instance cmDenPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem cm_point_den_padic (W : WeierstrassCurve.Affine ℤ)
    (P : (W.map (Int.castRingHom ℚ)).Point) (q : Nat.Primes) :
    max 1 ‖(bernardiX P : ℚ_[q.val])‖ * ‖(Nat.sqrt (bernardiX P).den : ℚ_[q.val])‖^2 = 1 :=
  cm_point_den_norm (K := ℚ_[q.val]) W P

end Q484.Signed

