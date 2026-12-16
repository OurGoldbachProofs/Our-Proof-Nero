import Q473Plus.Effect.CornerTransport

namespace Q473Plus.Effect.CornerTransport

variable {R : Type*} [Ring R] {e : R} {r : ℕ}

def ideal (e : R) : AddSubgroup R where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y hx hy
    change e * x = x at hx
    change e * y = y at hy
    change e * (x + y) = x + y
    rw [mul_add, hx, hy]
  neg_mem' := by
    intro x hx
    change e * x = x at hx
    change e * -x = -x
    rw [mul_neg, hx]

def projection (he : e * e = e) : R →+ ideal e where
  toFun x := ⟨e * x, show e * (e * x) = e * x by rw [← mul_assoc, he]⟩
  map_zero' := Subtype.ext (mul_zero e)
  map_add' x y := Subtype.ext (mul_add e x y)

def rightMul (e a : R) : ideal e →+ ideal e where
  toFun x := ⟨x.val * a, show e * (x.val * a) = x.val * a by
    rw [← mul_assoc, show e * x.val = x.val from x.property]⟩
  map_zero' := Subtype.ext (zero_mul a)
  map_add' x y := Subtype.ext (add_mul x.val y.val a)

variable (basis : ideal e ≃+ (Fin r → ℤ))

def rightMatrix (a : R) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun v := basis (rightMul e a (basis.symm v))
  map_add' v w := by rw [map_add, map_add, map_add]
  map_smul' c v := by
    change basis (rightMul e a (basis.symm (c • v))) = c • basis (rightMul e a (basis.symm v))
    rw [map_zsmul, map_zsmul, map_zsmul]

def coordinates (he : e * e = e) : Coordinates e r where
  encode := basis.toAddMonoidHom.comp (projection he)
  decode := (ideal e).subtype.comp basis.symm.toAddMonoidHom
  roundtrip v := by
    change basis (projection he (basis.symm v).val) = v
    have h : projection he (basis.symm v).val = basis.symm v :=
      Subtype.ext (basis.symm v).property
    rw [h, basis.apply_symm_apply]
  project a := by
    change (basis.symm (basis (projection he a))).val = e * a
    rw [basis.symm_apply_apply]
    rfl
  action a := (rightMatrix basis a).toMatrix'
  right v a := by
    rw [LinearMap.toMatrix'_mulVec]
    change (basis.symm (basis (rightMul e a (basis.symm v)))).val = (basis.symm v).val * a
    rw [basis.symm_apply_apply]
    rfl

end Q473Plus.Effect.CornerTransport
