import Q484.Crystal.SliceTangent

namespace Q484.Crystal
open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

def sliceMatrix (W T : WeierstrassCurve R) (l : Fin 5) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![![-T.a₁, 0, 2, 0, -(if l = 0 then 1 else 0)],
    ![-2 * T.a₂, 3, -W.a₁, 0, -(if l = 1 then 1 else 0)],
    ![-3 * T.a₃, W.a₁, 0, 2, -(if l = 2 then 1 else 0)],
    ![-4 * T.a₄, 2 * W.a₂, -W.a₃, -W.a₁, -(if l = 3 then 1 else 0)],
    ![-6 * T.a₆, W.a₄, 0, -W.a₃, -(if l = 4 then 1 else 0)]]

variable (W T : WeierstrassCurve R) (l : Fin 5) (v : Fin 5 → R)

theorem sliceMatrix_mulVec_zero :
    (sliceMatrix W T l).mulVec v 0 =
      -T.a₁ * v 0 + 2 * v 2 - (if l = 0 then v 4 else 0) := by
  simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul]
  ring

theorem sliceMatrix_mulVec_one :
    (sliceMatrix W T l).mulVec v 1 =
      -2 * T.a₂ * v 0 - W.a₁ * v 2 + 3 * v 1 - (if l = 1 then v 4 else 0) := by
  simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul]
  ring

theorem sliceMatrix_mulVec_two :
    (sliceMatrix W T l).mulVec v 2 =
      -3 * T.a₃ * v 0 + W.a₁ * v 1 + 2 * v 3 - (if l = 2 then v 4 else 0) := by
  simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul]
  ring

theorem sliceMatrix_mulVec_three :
    (sliceMatrix W T l).mulVec v 3 =
      -4 * T.a₄ * v 0 - W.a₃ * v 2 + 2 * W.a₂ * v 1 - W.a₁ * v 3 - (if l = 3 then v 4 else 0) := by
  simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul]
  ring

theorem sliceMatrix_mulVec_four :
    (sliceMatrix W T l).mulVec v 4 =
      -6 * T.a₆ * v 0 + W.a₄ * v 1 - W.a₃ * v 3 - (if l = 4 then v 4 else 0) := by
  simp [sliceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul]
  ring

theorem sliceMatrix_map (f : R →+* S) :
    (sliceMatrix W T l).map f = sliceMatrix (W.map f) (T.map f) l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sliceMatrix, WeierstrassCurve.map, map_ofNat]
  all_goals split_ifs <;> simp_all

variable {k : Type*} [Field k]

theorem sliceMatrix_mulVec_tangent (E : WeierstrassCurve k) (m : Fin 5)
    (x : Fin 5 → k) (i : Fin 5) :
    (sliceMatrix E E m).mulVec x i =
      sliceTangent E (fun j => x j.castSucc) i - (if m = i then x 4 else 0) := by
  fin_cases i
  · exact sliceMatrix_mulVec_zero E E m x
  · exact sliceMatrix_mulVec_one E E m x
  · exact sliceMatrix_mulVec_two E E m x
  · exact sliceMatrix_mulVec_three E E m x
  · exact sliceMatrix_mulVec_four E E m x

theorem sliceMatrix_injective (E : WeierstrassCurve k) (m : Fin 5)
    (h : ∀ w : Fin 4 → k, (∀ i : Fin 5, i ≠ m → sliceTangent E w i = 0) → w = 0) :
    Function.Injective (sliceMatrix E E m).mulVec := by
  intro x y he
  apply sub_eq_zero.mp
  have hz : (sliceMatrix E E m).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, he, sub_self]
  have hw : (fun j : Fin 4 => (x - y) j.castSucc) = 0 := by
    apply h
    intro i hi
    have hh := congrFun hz i
    rw [sliceMatrix_mulVec_tangent, ite_eq_right (Ne.symm hi), sub_zero] at hh
    exact hh
  have ht : sliceTangent E 0 m = 0 := by
    fin_cases m <;> simp [sliceTangent]
  have hh := congrFun hz m
  rw [sliceMatrix_mulVec_tangent, hw, ht, ite_eq_left rfl, zero_sub, Pi.zero_apply,
    neg_eq_zero] at hh
  funext i
  fin_cases i
  · exact congrFun hw 0
  · exact congrFun hw 1
  · exact congrFun hw 2
  · exact congrFun hw 3
  · exact hh

end Q484.Crystal

