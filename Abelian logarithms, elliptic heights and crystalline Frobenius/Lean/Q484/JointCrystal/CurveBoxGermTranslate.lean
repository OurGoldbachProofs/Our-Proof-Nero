import Mathlib

namespace Q484.JointCrystal
open Filter
noncomputable section

variable {G K : Type*} [AddCommGroup K]

def curveBoxGermConst : K →+ Germ (cofinite : Filter G) K where
  toFun a := (fun _ : G => a)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem curveBoxGermConst_coe (a : K) :
    curveBoxGermConst (G := G) a = ↑(fun _ : G => a) := rfl

theorem curveBoxGermConst_injective [Infinite G] :
    Function.Injective (curveBoxGermConst (G := G) (K := K)) := by
  intro a b h
  rw [curveBoxGermConst_coe, curveBoxGermConst_coe] at h
  obtain ⟨_, he⟩ := (Germ.coe_eq.mp h).exists
  exact he

variable [AddCommGroup G]

def curveBoxGermTranslate (P : G) :
    Germ (cofinite : Filter G) K →+ Germ (cofinite : Filter G) K where
  toFun f := f.compTendsto (fun X => P + X)
    (show Function.Injective (fun X => P + X) from fun _ _ h => add_left_cancel h).tendsto_cofinite
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

theorem curveBoxGermTranslate_coe (P : G) (f : G → K) :
    curveBoxGermTranslate P (↑f : Germ (cofinite : Filter G) K) =
      ↑(fun X => f (P + X)) := rfl

theorem curveBoxGermTranslate_add (P Q : G) (f : Germ (cofinite : Filter G) K) :
    curveBoxGermTranslate (P + Q) f = curveBoxGermTranslate P (curveBoxGermTranslate Q f) := by
  refine Germ.inductionOn f fun g => ?_
  rw [curveBoxGermTranslate_coe, curveBoxGermTranslate_coe, curveBoxGermTranslate_coe]
  apply Germ.coe_eq.mpr
  filter_upwards with X
  simp only [add_assoc, add_left_comm, add_comm]

theorem curveBoxGermTranslate_zero (f : Germ (cofinite : Filter G) K) :
    curveBoxGermTranslate (0 : G) f = f := by
  refine Germ.inductionOn f fun g => ?_
  rw [curveBoxGermTranslate_coe]
  simp only [zero_add]

theorem curveBoxGermTranslate_const (P : G) (a : K) :
    curveBoxGermTranslate P (curveBoxGermConst a) = curveBoxGermConst a := rfl

end
end Q484.JointCrystal
