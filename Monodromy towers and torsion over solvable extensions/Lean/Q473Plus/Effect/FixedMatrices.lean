import Q473Plus.Effect.MarkedDescent
import Q473Plus.Effect.MatrixMatch
namespace Q473Plus.Effect.Coleman
open scoped Matrix
variable {E Γ R : Type*} [Ring E] [StarRing E] [NormedRing R] [StarRing R]

def invariantRing (γ : Γ → E ≃+* E) : Subring E where
  carrier := {x | ∀ a, γ a x = x}
  one_mem' a := map_one _
  zero_mem' a := map_zero _
  add_mem' := by
    intro x y hx hy a
    rw [map_add, hx a, hy a]
  mul_mem' := by
    intro x y hx hy a
    rw [map_mul, hx a, hy a]
  neg_mem' := by
    intro x hx a
    rw [map_neg, hx a]

theorem matrices_of_fixed (γ : Γ → E ≃+* E)
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (A B : invariantRing γ)
    (f : Eˣ) (fixed : ∀ a, γ a (f:E) = (f:E))
    (pol : star (f:E) * B.val * (f:E) = A.val) :
    ∃ F H : Matrix (Fin 4) (Fin 4) R, F*H = 1 ∧ H*F = 1 ∧
      (∀ i j, F i j ∈ L) ∧ (∀ i j, H i j ∈ L) ∧ Fᴴ * ι B * F = ι A := by
  have inv (a : Γ) : γ a (↑(f⁻¹):E) = (↑(f⁻¹):E) := by
    have e := congrArg (γ a) f.val_inv
    rw [map_mul, fixed, map_one] at e
    exact left_inv_eq_right_inv f.inv_val e |>.symm
  let F : invariantRing γ := ⟨f,fixed⟩
  let H : invariantRing γ := ⟨↑(f⁻¹),inv⟩
  let D : invariantRing γ := ⟨star (f:E),fun a => by rw [adj, fixed]⟩
  have fh : F * H = 1 := Subtype.ext f.val_inv
  have hf : H * F = 1 := Subtype.ext f.inv_val
  have pres : D * B * F = A := Subtype.ext pol
  refine ⟨ι F,ι H,?_,?_,integral F,integral H,?_⟩
  · rw [← map_mul, fh, map_one]
  · rw [← map_mul, hf, map_one]
  · rw [← invol F D rfl, ← map_mul, ← map_mul, pres]

end Q473Plus.Effect.Coleman
