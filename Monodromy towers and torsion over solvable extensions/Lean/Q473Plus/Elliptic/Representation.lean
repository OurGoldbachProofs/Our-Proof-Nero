import Q473Plus.Elliptic.Cayley
import Q473Plus.Elliptic.Theta

namespace Q473Plus.Elliptic.Theta
open Matrix
variable {R G : Type*} [CommRing R] [Group G]

def rep (a : R) (x : Triple R) := scalarPlus a ((2 : R) • x)

theorem rep_mul (a b : R) (x y : Triple R) :
    rep a x * rep b y = rep (a*b + 2*pairing x y) (a • y + b • x + comm x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep,scalarPlus,matrix,comm,pairing,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem rep_one : rep (1 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,scalarPlus,matrix]

theorem rep_inv (a : R) (x : Triple R) (h : (rep a x).det = 1) :
    rep a x * rep a (-x) = 1 := by
  simp [Matrix.det_fin_two,rep,scalarPlus,matrix] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep,scalarPlus,matrix,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

variable [IsDomain R] [CharZero R]

theorem rep_injective {a b : R} {x y : Triple R} (h : rep a x = rep b y) :
    a = b ∧ x = y := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 1 1) h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 1) h
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 1 0) h
  simp [rep,scalarPlus,matrix] at h00 h11 h01 h10
  have hab : a = b := by
    apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
    linear_combination h00 + h11
  refine ⟨hab,?_⟩
  ext
  · apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
    linear_combination h00 - hab
  · exact h01
  · exact h10

def chartOf (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (a : G → R) (x : G → Triple R) (unit : ∀ g, IsUnit (a g))
    (det : ∀ g, (ρ g).det = 1) (form : ∀ g, ρ g = rep (a g) (x g)) :
    Chart R G :=
  have mul (g h : G) : a (g*h) = a g * a h + 2 * pairing (x g) (x h) ∧
      x (g*h) = a g • x h + a h • x g + comm (x g) (x h) := by
    apply rep_injective
    rw [← form, map_mul,form g,form h,rep_mul]
  have inv (g : G) : a g⁻¹ = a g ∧ x g⁻¹ = -x g := by
    apply rep_injective
    have d := det g
    rw [form] at d
    have e := rep_inv _ _ d
    rw [← form] at e
    rw [← form]
    calc
      ρ g⁻¹ = ρ g⁻¹ * (ρ g * rep (a g) (-x g)) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  { a := a
    t := x
    unit := unit
    one := (rep_injective (show rep (a 1) (x 1) = rep (1 : R) 0 by
      rw [← form,map_one,rep_one])).2
    inv := fun g => (inv g).2
    invA := fun g => (inv g).1
    mul := fun g h => (mul g h).2
    swap := by
      intro g h
      rw [(mul g h).1,(mul h g).1]
      unfold pairing
      ring }

end Q473Plus.Elliptic.Theta
