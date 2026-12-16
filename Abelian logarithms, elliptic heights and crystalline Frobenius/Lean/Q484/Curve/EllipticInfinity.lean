import Q484.Curve.EllipticPoints
import Q484.Curve.LocalHensel

namespace Q484.Curve
open Polynomial IsLocalRing WeierstrassCurve.Affine
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]

theorem infinityUnique {t u w : R} (ht : t ∈ maximalIdeal R)
    (hu : u = t^3 - t*u^2) (hw : w = t^3 - t*w^2) : u = w := by
  have hn : 1 + t*(u+w) ≠ 0 := by
    intro h
    have h1 : (1 : R) ∈ maximalIdeal R := by
      rw [show (1 : R) = -(t*(u+w)) by linear_combination h]
      exact (maximalIdeal R).neg_mem ((maximalIdeal R).mul_mem_right _ ht)
    exact h1 isUnit_one
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (u-w)*(1+t*(u+w)) = 0 by
    linear_combination hu - hw)).resolve_right hn

theorem infinityExists (t : R) (ht : t ∈ maximalIdeal R) :
    ∃! w : R, w = t^3 - t*w^2 := by
  let f : R[X] := X^2 + X - C (t^4)
  have hm : f.Monic := by
    unfold f
    rw [add_sub_assoc]
    apply (monic_X_pow 2).add_of_left
    rw [degree_X_pow, degree_X_sub_C]
    norm_num
  have h : f.eval 0 ∈ maximalIdeal R := by
    simpa [f] using (maximalIdeal R).neg_mem
      (show t^4 ∈ maximalIdeal R by
        rw [pow_succ]; exact (maximalIdeal R).mul_mem_left _ ht)
  have hd : IsUnit (f.derivative.eval 0) := by
    simp [f, derivative_pow]
  obtain ⟨z,hz,hz0⟩ := HenselianLocalRing.is_henselian f hm 0 h hd
  simp only [f, IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hz
  rw [sub_zero] at hz0
  have hu : IsUnit (1+z) := by
    by_contra hn
    have hh : 1 + z ∈ maximalIdeal R := hn
    have hh1 : (1 : R) ∈ maximalIdeal R := by simpa using (maximalIdeal R).sub_mem hh hz0
    exact hh1 isUnit_one
  obtain ⟨w,hw⟩ := (hu.dvd : 1 + z ∣ t^3)
  have he : t*w = z := by
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination -t * hw - hz
  have eq : w = t^3 - t*w^2 := by linear_combination -hw + w * he
  exact ⟨w,eq,fun _ hv => infinityUnique ht hv eq⟩

def infinityW (t : R) (ht : t ∈ maximalIdeal R) : R :=
  (infinityExists t ht).exists.choose

theorem infinityW_eq (t : R) (ht : t ∈ maximalIdeal R) :
    infinityW t ht = t^3 - t*(infinityW t ht)^2 :=
  (infinityExists t ht).exists.choose_spec

theorem infinityW_ne {t : R} (ht : t ∈ maximalIdeal R) (hn : t ≠ 0) :
    infinityW t ht ≠ 0 := by
  intro e
  have h := infinityW_eq t ht
  rw [e] at h
  exact pow_ne_zero 3 hn (by simpa using h.symm)

variable {K : Type*} [Field K]

theorem infinityCoordinates {t w : K} (hw : w = t^3 - t*w^2) (hn : w ≠ 0) :
    (descentCurve K).Equation (t/w) (-1/w) ∧ -(t/w)/(-1/w) = t := by
  rw [descentCurveEquation]
  constructor
  · field_simp
    linear_combination hw
  · field_simp

def infinityPoint [CharZero K] (j : R →+* K) (hj : Function.Injective j)
    (t : R) (ht : t ∈ maximalIdeal R) (hn : t ≠ 0) : (descentCurve K).Point := by
  have hw : j (infinityW t ht) = (j t)^3 - j t * (j (infinityW t ht))^2 := by
    simpa only [map_sub, map_pow, map_mul] using congrArg j (infinityW_eq t ht)
  have nz := (map_ne_zero_iff j hj).mpr (infinityW_ne ht hn)
  exact .some _ _ (equation_iff_nonsingular.mp (infinityCoordinates hw nz).1)

end
end Q484.Curve


