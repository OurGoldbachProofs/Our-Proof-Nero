import Mathlib

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing

theorem trace_residue_ratios_shift {L : Type*} [Field L] (B : ValuationSubring L)
    (x y : L) (hx : x ∉ B) (hy : y ≠ 0)
    (h : ∃ u v : B, B.toSubring.subtype u = x/y ∧ B.toSubring.subtype v = y⁻¹ ∧
      residue B u = 0 ∧ residue B v = 0) (a b : B) :
    x ≠ B.toSubring.subtype a ∧ y ≠ B.toSubring.subtype b ∧
    ∃ u v : B, B.toSubring.subtype u = (x-B.toSubring.subtype a)/(y-B.toSubring.subtype b) ∧
      B.toSubring.subtype v = (y-B.toSubring.subtype b)⁻¹ ∧
      residue B u = 0 ∧ residue B v = 0 := by
  let i := B.toSubring.subtype
  obtain ⟨u,v,hu,hv,ru,rv⟩ := h
  change i u = x/y at hu
  change i v = y⁻¹ at hv
  let d : B := 1-b*v
  have rd : residue B d = 1 := by simp [d,rv]
  have hd : IsUnit d := (residue_ne_zero_iff_isUnit d).mp (by rw [rd]; exact one_ne_zero)
  let w : B := ↑(hd.unit⁻¹)
  have hw : w * d = 1 := by
    unfold w
    exact hd.unit.inv_val
  have e : i w * (y-i b) = y := by
    have g := congrArg i hw
    rw [map_mul, map_one] at g
    have f : i d * y = y-i b := by
      unfold d
      rw [map_sub,map_one,map_mul,hv,sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hy,mul_one]
    rw [← f,← mul_assoc,g,one_mul]
  have hn : y ≠ i b := by
    intro he
    apply hy
    exact e.symm.trans (by rw [he,sub_self,mul_zero])
  refine ⟨fun he => hx (by rw [he]; exact a.property),hn,(u-a*v)*w,v*w,?_,?_,?_,?_⟩
  · change i ((u-a*v)*w) = (x-i a)/(y-i b)
    apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
    rw [map_mul,mul_assoc,e,map_sub,map_mul,hu,hv,sub_mul,div_mul_cancel₀ _ hy,
      mul_assoc,inv_mul_cancel₀ hy,mul_one]
  · change i (v*w) = (y-i b)⁻¹
    rw [← one_div]
    apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
    rw [map_mul,mul_assoc,e,hv,inv_mul_cancel₀ hy]
  · simp [ru,rv]
  · simp [rv]

end Q484.Crystal



