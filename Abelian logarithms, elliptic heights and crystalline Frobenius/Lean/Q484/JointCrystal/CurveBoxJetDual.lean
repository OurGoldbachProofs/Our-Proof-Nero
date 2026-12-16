import Mathlib

namespace Q484.JointCrystal
noncomputable section
variable {K : Type*} [Field K]

def curveBoxJetUnit (t : K) : (DualNumber K)ˣ where
  val := (1,-t)
  inv := (1,t)
  val_inv := TrivSqZeroExt.ext (one_mul _) (by
    change 1*t + -t*1 = 0
    simp)
  inv_val := TrivSqZeroExt.ext (one_mul _) (by
    change 1*(-t) + t*1 = 0
    simp)

theorem curveBoxJetUnit_val (t : K) :
    (curveBoxJetUnit t).val = 1-DualNumber.eps*TrivSqZeroExt.inl t := by
  apply TrivSqZeroExt.ext
  · change (1 : K) = 1-0*t
    simp
  · change -t = 0-(0*0+1*t)
    simp

theorem curveBoxJetUnit_mul (s t : K) :
    curveBoxJetUnit s * curveBoxJetUnit t = curveBoxJetUnit (s+t) := by
  apply Units.ext
  apply TrivSqZeroExt.ext
  · exact one_mul _
  · change 1*(-t) + -s*1 = -(s+t)
    ring

variable (K)

def curveBoxJetSubgroup : Subgroup (DualNumber K)ˣ where
  carrier := {u | u.val.fst = 1}
  one_mem' := rfl
  mul_mem' := by
    intro u v hu hv
    change u.val.fst * v.val.fst = 1
    rw [show u.val.fst = 1 from hu,show v.val.fst = 1 from hv,one_mul]
  inv_mem' := by
    intro u hu
    have eq := congrArg TrivSqZeroExt.fst u.val_inv
    change u.val.fst * (u⁻¹).val.fst = 1 at eq
    rw [show u.val.fst = 1 from hu,one_mul] at eq
    exact eq

def curveBoxJetDual : K ≃+ Additive (curveBoxJetSubgroup K) where
  toFun t := Additive.ofMul ⟨curveBoxJetUnit t,rfl⟩
  invFun u := -u.toMul.val.val.snd
  left_inv t := neg_neg t
  right_inv u := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact TrivSqZeroExt.ext (show (1 : K) = u.toMul.val.val.fst from
      (show u.toMul.val.val.fst = 1 from u.toMul.property).symm) (neg_neg _)
  map_add' s t := by
    apply Additive.toMul.injective
    exact Subtype.ext (curveBoxJetUnit_mul s t).symm

def curveBoxJetRead := (curveBoxJetDual K).symm

theorem curveBoxJetRead_apply (u : Additive (curveBoxJetSubgroup K)) :
    curveBoxJetRead K u = -u.toMul.val.val.snd := rfl

def curveBoxJetIncl : K →+ Additive (DualNumber K)ˣ :=
  (curveBoxJetSubgroup K).subtype.toAdditive.comp (curveBoxJetDual K).toAddMonoidHom

def curveBoxJetRed : Additive (DualNumber K)ˣ →+ Additive Kˣ :=
  (Units.map (TrivSqZeroExt.fstHom K K K).toRingHom.toMonoidHom).toAdditive

theorem curveBoxJetIncl_injective : Function.Injective (curveBoxJetIncl K) := by
  intro s t h
  exact neg_injective (congrArg (fun u : Additive (DualNumber K)ˣ => u.toMul.val.snd) h)

theorem curveBoxJetRed_surjective : Function.Surjective (curveBoxJetRed K) := by
  intro u
  refine ⟨Additive.ofMul (Units.map (TrivSqZeroExt.inlHom K K).toMonoidHom u.toMul),?_⟩
  apply Additive.toMul.injective
  exact Units.ext rfl

theorem curveBoxJetRed_exact (u : Additive (DualNumber K)ˣ) :
    curveBoxJetRed K u = 0 ↔ ∃ t, curveBoxJetIncl K t = u := by
  constructor
  · intro h
    have e : u.toMul.val.fst = 1 := congrArg (fun a : Additive Kˣ => a.toMul.val) h
    refine ⟨-u.toMul.val.snd,?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact TrivSqZeroExt.ext e.symm (neg_neg _)
  · rintro ⟨t,rfl⟩
    apply Additive.toMul.injective
    exact Units.ext rfl

end
end Q484.JointCrystal
