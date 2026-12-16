import Mathlib

/-! §2, lines 718–727. Use the character basis from finite Pontryagin
duality. A forward shift on columns acts by pullback by the inverse shift
on coefficient functions. The rectangle number is a spectator. -/

noncomputable section
namespace Q484.Compression

variable {G : Type*} [AddCommGroup G]

def rectangleShift (c : ℂ) (a : G) : Module.End ℂ (G → ℂ) where
  toFun f x := c * f (x - a)
  map_add' f g := by funext x; exact mul_add _ _ _
  map_smul' r f := by funext x; exact mul_left_comm c r (f (x - a))

variable [Finite G]

theorem rectangleShift_mode (c : ℂ) (a : G) (χ : AddChar G ℂ) :
    rectangleShift c a (AddChar.complexBasis G χ) =
      (c * χ (-a)) • AddChar.complexBasis G χ := by
  rw [AddChar.complexBasis_apply]
  funext x
  change c * χ (x - a) = c * χ (-a) * χ x
  rw [sub_eq_add_neg, add_comm x, AddChar.map_add_eq_mul, mul_assoc]

theorem rectangleShift_repr (c : ℂ) (a : G) (f : G → ℂ) (χ : AddChar G ℂ) :
    (AddChar.complexBasis G).repr (rectangleShift c a f) χ =
      (c * χ (-a)) * (AddChar.complexBasis G).repr f χ := by
  let b := AddChar.complexBasis G
  have h : (b.coord χ).comp (rectangleShift c a) = (c * χ (-a)) • b.coord χ := by
    apply b.ext
    intro ψ
    rw [LinearMap.comp_apply, LinearMap.smul_apply]
    change b.coord χ (rectangleShift c a (AddChar.complexBasis G ψ)) =
      (c * χ (-a)) • b.coord χ (AddChar.complexBasis G ψ)
    rw [rectangleShift_mode, map_smul]
    by_cases e : ψ = χ
    · subst ψ; rfl
    · classical
      change (c * ψ (-a)) • b.repr (b ψ) χ = (c * χ (-a)) • b.repr (b ψ) χ
      rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm e), smul_zero, smul_zero]
  exact DFunLike.congr_fun h f

theorem rectangleShift_repeat {ι : Type*} (c : ℂ) (a : G)
    (f : ι → G → ℂ) (χ : AddChar G ℂ) :
    (fun i => (AddChar.complexBasis G).repr (rectangleShift c a (f i)) χ) =
      (c * χ (-a)) • (fun i => (AddChar.complexBasis G).repr (f i) χ) := by
  funext i
  exact rectangleShift_repr c a (f i) χ

end Q484.Compression
