import Q473Plus.Surface.OddRoot
import Q473Plus.Surface.CoordinateFormula
import Q473Plus.Surface.AdelicUnits

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem sextic_exponent (hp5 : 5 ≤ p) (hD : ¬ IsSquare (PadicInt.toZMod D))
    (x : QuadraticAlgebra ℤ_[p] D 0) (q a h L r : ℕ)
    (hq : 2 ≤ q) (hr : 4*L ≤ r)
    (hx : x.norm = 1) (ho : orderOf x = 2^q-1)
    (red : orderOf (quadReduce D x) = 2^q-1) (hn : x^(p+1) = 1)
    (odd : Odd (2^q-1 : ℕ)) :
    let v := 1 + star (x^(2^a))
    ((surfaceProduct D ((p : ℤ_[p])^L) 1 (x^(2^h)).re (x^(2^h)).im v.re v.im).toAddSubgroup.map
      (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup =
      p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  have hp : 2 < p := by omega
  let z := x^(2^a)
  let v := 1 + star z
  let y := x^(2^h) * star z
  have pow (n : ℕ) : (x^n)^(2^q-1) = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,← ho,pow_orderOf_eq_one,one_pow]
  have starPow : (star z)^(2^q-1) = 1 := by rw [← star_pow,pow,star_one]
  have hv : IsUnit v.norm := isUnit_iff_norm_isUnit.mp
    (by unfold v; rw [add_comm]; exact root_plus_unit hp odd _ starPow)
  have hy : y.norm = 1 := by
    unfold y z
    rw [map_mul,QuadraticAlgebra.norm_star,map_pow,map_pow,hx,one_pow,one_pow,one_mul]
  have ey : y^(2^q-1) = 1 := by rw [show y = x^(2^h)*star z from rfl,mul_pow,pow,starPow,one_mul]
  have hz : z * star z = 1 := by
    rw [← algebraMap_norm_eq_mul_star]
    simp [z,hx]
  have rel : x^(2^h)*v = y*star v := by
    unfold y v
    rw [star_add,star_one,star_star,mul_assoc,mul_add (star z),mul_one,
      mul_comm (star z) z,hz,add_comm (star z)]
  have hit : y = 1 ↔ h ≡ a [MOD q] := by
    have hf := isOfFinOrder_iff_pow_eq_one.mpr
      (show ∃ n : ℕ, 0 < n ∧ x^n=1 from
        ⟨2^q-1,odd.pos,by rw [← ho,pow_orderOf_eq_one]⟩)
    rw [← mersenne_iff hq,← ho,← hf.pow_eq_pow_iff_modEq]
    constructor
    · intro e
      calc
        x^(2^h) = x^(2^h)*(star z*z) := by rw [mul_comm (star z),hz,mul_one]
        _ = z := by rw [← mul_assoc,show x^(2^h)*star z = 1 from e,one_mul]
    · intro e
      unfold y
      rw [e]
      exact hz
  let T := if h ≡ a [MOD q] then L else 0
  have hd : (p : ℤ_[p])^T ∣ y.im := by
    unfold T
    split
    · rename_i e
      rw [hit.mpr e,im_one]; exact dvd_zero _
    · simp
  have he : T = L ∨ y.im ∣ (p : ℤ_[p])^T := by
    unfold T
    split
    · exact Or.inl rfl
    · rename_i e
      exact Or.inr (quadRatioImUnit hp5 hD hq x red hn h a (fun f => e f.symm)).dvd
  have bound : 4*L ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
  have H := coordinate_exponent (x^(2^h)) v y L (r*2^h) 0 T
    (by rw [map_pow,hx,one_pow]) hv rel bound (Nat.zero_le _) (by unfold T; split <;> omega)
    (root_real_unit hp odd y hy ey) hd he
  rw [pow_zero] at H
  dsimp only
  refine H.trans ?_
  congr 1
  rw [Nat.mul_assoc 4 r]
  unfold T
  omega

end Q473Plus.Surface
