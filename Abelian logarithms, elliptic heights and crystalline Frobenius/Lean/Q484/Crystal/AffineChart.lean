import Mathlib

namespace Q484.Crystal
open Polynomial
noncomputable section

variable {k : Type*} [Field k] (E : WeierstrassCurve.Affine k)

def affineOpen : Set E.Point := {P | P ≠ .zero}

def affineCoords : E.Point → Bool → k
  | .zero => fun _ => 0
  | .some x y _ => fun b => if b then y else x

def affineLinear : k[X] := C E.a₁ * X + C E.a₃

def affineCubic : k[X] := X^3 + (C E.a₂ * X^2 + C E.a₄ * X + C E.a₆)

theorem affineOpen_finite : (affineOpen E)ᶜ.Finite := by
  simp [affineOpen]

theorem affineCoords_inj : Set.InjOn (affineCoords E) (affineOpen E) := by
  rintro (_ | ⟨x,y,h⟩) hp (_ | ⟨u,v,g⟩) hq eq
  · rfl
  · exact (hp rfl).elim
  · exact (hq rfl).elim
  · have ex : x = u := congrFun eq false
    have ey : y = v := congrFun eq true
    subst u v
    rfl

theorem affineLinear_degree : (affineLinear E).natDegree ≤ 1 := by
  unfold affineLinear
  compute_degree

theorem affineCubic_degree : (affineCubic E).natDegree = 3 := by
  unfold affineCubic
  compute_degree
  all_goals norm_num

theorem affineCoords_curve (P : E.Point) (hp : P ∈ affineOpen E) :
    affineCoords E P true ^ 2 + (affineLinear E).eval (affineCoords E P false) *
      affineCoords E P true = (affineCubic E).eval (affineCoords E P false) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have he := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at he
    simp [affineCoords, affineLinear, affineCubic]
    linear_combination he

end
end Q484.Crystal
