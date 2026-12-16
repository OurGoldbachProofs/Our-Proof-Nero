import Q473Plus.Exact.RealizationSymplectic
namespace Q473Plus

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V]

theorem scalar_of_transvections (B : V →ₗ[R] V →ₗ[R] R)
    (alt : ∀ x, B x x = 0) (w v : V) (hw : B w v = 1) (f : V →ₗ[R] V)
    (comm : ∀ x : V, ∃ c : R, c ≠ 0 ∧ ∀ y : V,
      f (y + (c * B y x) • x) = f y + (c * B (f y) x) • x) :
    ∃ a : R, ∀ x, f x = a • x := by
  have basic (x y : V) : B y x • f x = B (f y) x • x := by
    obtain ⟨c,hc,h⟩ := comm x
    have e := h y
    rw [map_add,map_smul,mul_smul,mul_smul] at e
    exact smul_right_injective V hc (add_left_cancel e)
  have hvw : B v w = -1 := by
    have e := alt (v + w)
    simp only [map_add,LinearMap.add_apply,alt,hw,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  let a := -B (f v) w
  have hfw : f w = a • w := by
    have e := basic w v
    rw [hvw,neg_smul,one_smul] at e
    simpa [a] using congrArg Neg.neg e
  have good (x : V) (hx : B w x ≠ 0) : f x = a • x := by
    have e := basic x w
    rw [hfw,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm,mul_smul] at e
    exact smul_right_injective V hx e
  refine ⟨a,fun x => ?_⟩
  by_cases hx : B w x = 0
  · have e := good (x+v) (by simp [hx,hw])
    rw [map_add,smul_add,good v (by simp [hw])] at e
    exact add_right_cancel e
  · exact good x hx

end Q473Plus


