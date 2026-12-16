import Mathlib

namespace Q484.Crystal
open TrivSqZeroExt
variable {k D : Type*} [Field k] [CommRing D] [Algebra k D] (η : D →ₐ[k] k)

theorem trace_dual_lift (L : D →ₗ[k] k)
    (kill : ∀ x ∈ (RingHom.ker η)^2, L x = 0) :
    ∃ v : D →ₐ[k] DualNumber k, (∀ r, (v r).fst = η r) ∧
      ∀ r, (v r).snd = L (r - algebraMap k D (η r)) := by
  let d : D →ₗ[k] k := L.comp (LinearMap.id -
    (Algebra.linearMap k D).comp η.toLinearMap)
  have val (x : D) : d x = L (x - algebraMap k D (η x)) := rfl
  have com (t : k) : d (algebraMap k D t) = 0 := by
    rw [val,η.commutes]
    change L (algebraMap k D t - algebraMap k D t) = 0
    rw [sub_self,map_zero]
  have mem (r : D) : r - algebraMap k D (η r) ∈ RingHom.ker η := by
    rw [RingHom.mem_ker,map_sub,η.commutes]
    exact sub_self _
  have prod (r s : D) : d (r*s) = η r * d s + η s * d r := by
    rw [val,val,val,← smul_eq_mul (η r),← smul_eq_mul (η s),← map_smul,← map_smul,
      ← map_add,← sub_eq_zero,← map_sub]
    apply kill
    rw [pow_two]
    convert Ideal.mul_mem_mul (mem r) (mem s) using 1
    rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    ring
  have sm (u v : TrivSqZeroExt k k) :
      (u*v).snd = u.fst * v.snd + v.fst * u.snd := by
    rw [TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
  let v : D →ₐ[k] DualNumber k := {
    toFun := fun r => ⟨η r,d r⟩
    map_zero' := by
      apply TrivSqZeroExt.ext
      · exact map_zero η
      · exact map_zero d
    map_one' := by
      apply TrivSqZeroExt.ext
      · exact map_one η
      · change d 1 = 0
        simpa only [map_one] using com 1
    map_add' := fun r s => by
      apply TrivSqZeroExt.ext
      · exact map_add η r s
      · exact map_add d r s
    map_mul' := fun r s => by
      apply TrivSqZeroExt.ext
      · exact map_mul η r s
      · exact (prod r s).trans (sm ⟨η r,d r⟩ ⟨η s,d s⟩).symm
    commutes' := fun t => by
      apply TrivSqZeroExt.ext
      · exact η.commutes t
      · exact com t }
  exact ⟨v,fun _ => rfl,val⟩

theorem trace_dual_cotangent
    (h : ∀ v : D →ₐ[k] DualNumber k, (∀ r, (v r).fst = η r) →
      v = (Algebra.ofId k (DualNumber k)).comp η) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  apply le_antisymm _ (Ideal.pow_le_self two_ne_zero)
  intro r hr
  let q := Ideal.Quotient.mkₐ k ((RingHom.ker η)^2)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q r = 0
  apply (Module.forall_dual_apply_eq_zero_iff k (q r)).mp
  intro φ
  obtain ⟨v,hv,vs⟩ := trace_dual_lift η (φ.comp q.toLinearMap) (by
    intro x hx
    have he : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    change φ (q x) = 0
    rw [he,map_zero])
  have eq := vs r
  rw [h v hv,RingHom.mem_ker.mp hr,map_zero,sub_zero] at eq
  exact eq.symm

end Q484.Crystal
