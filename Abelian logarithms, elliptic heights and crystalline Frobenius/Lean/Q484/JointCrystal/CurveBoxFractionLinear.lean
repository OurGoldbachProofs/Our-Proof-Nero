import Mathlib

namespace Q484.JointCrystal
open scoped nonZeroDivisors
open FractionalIdeal
set_option maxHeartbeats 1600000

theorem curveBoxFractionLinear {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L]
    (A B : FractionalIdeal R⁰ L) (e : (A : Submodule R L) ≃ₗ[R] (B : Submodule R L))
    (a : (A : Submodule R L)) (ha : (a : L) ≠ 0) :
    ∃ f : L, (∀ x : (A : Submodule R L), (e x : L) = f * (x : L)) ∧
      spanSingleton R⁰ f * A = B := by
  let f : L := (e a : L) / (a : L)
  have scale (x : (A : Submodule R L)) : (e x : L) = f * (x : L) := by
    obtain ⟨u,v,hv,h⟩ := IsFractionRing.div_surjective R ((x : L)/(a : L))
    have hv' : algebraMap R L v ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hv (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
    have div : (x : L)/(a : L) = algebraMap R L u / algebraMap R L v := by
      first | exact h | exact h.symm
    have eq : v • x = u • a := by
      apply Subtype.ext
      change v • (x : L) = u • (a : L)
      rw [Algebra.smul_def,Algebra.smul_def,mul_comm (algebraMap R L v)]
      exact (div_eq_div_iff ha hv').mp div
    have ee := congrArg e eq
    rw [map_smul,map_smul] at ee
    have he := congrArg (fun y : (B : Submodule R L) => (y : L)) ee
    change v • (e x : L) = u • (e a : L) at he
    rw [Algebra.smul_def,Algebra.smul_def] at he
    rw [show f * (x : L) = (e a : L) * ((x : L)/(a : L)) by unfold f; ring,div]
    field_simp
    <;> linear_combination he
  refine ⟨f,scale,?_⟩
  ext z
  rw [mem_singleton_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← scale (⟨x,hx⟩ : (A : Submodule R L))]
    exact (e ⟨x,hx⟩).property
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    exact ⟨x.val,x.property,(congrArg Subtype.val hx).symm.trans (scale x)⟩

end Q484.JointCrystal
