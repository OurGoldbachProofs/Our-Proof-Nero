import Q484.Curve.StackedIsogeny

namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section
variable {G B : Type*} [AddCommGroup G] [AddCommGroup B]

private theorem stackedComp (f : G →+ B) (g : B →+ G) (d : ℕ)
    (h : ∀ x, g (f x) = d • x) (z : ℚ ⊗[ℤ] G) :
    (g.toIntLinearMap.baseChange ℚ) ((f.toIntLinearMap.baseChange ℚ) z) = (d : ℚ) • z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    change a ⊗ₜ[ℤ] g (f x) = _
    rw [h,Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℤ ℚ G a) d x

def stackedPointEquiv (f : G →+ B) (g : B →+ G) (d : ℕ) (hd : 0 < d)
    (h : ∀ x, g (f x) = d • x) (k : ∀ y, f (g y) = d • y) :
    (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B) := by
  refine LinearEquiv.ofBijective (f.toIntLinearMap.baseChange ℚ) ⟨?_,?_⟩
  · intro x y hxy
    have he := congrArg (g.toIntLinearMap.baseChange ℚ) hxy
    rw [stackedComp f g d h, stackedComp f g d h] at he
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℚ) ≠ 0) he
  · intro y
    refine ⟨(d : ℚ)⁻¹ • (g.toIntLinearMap.baseChange ℚ) y,?_⟩
    rw [map_smul,stackedComp g f d k,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]

variable {I : Type*} [Fintype I] (e : I → ℕ)
    {N : I → Type*} [∀ i, AddCommGroup (N i)]
    (f : G →+ (∀ i, Fin (e i) → N i)) (g : (∀ i, Fin (e i) → N i) →+ G)
    (d : ℕ) (hd : 0 < d) (h : ∀ x, g (f x) = d • x) (k : ∀ y, f (g y) = d • y)

def stackedRationalPoints :
    (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (∀ i, Fin (e i) → ℚ ⊗[ℤ] N i) :=
  (stackedPointEquiv f g d hd h k).trans
    ((TensorProduct.piRight ℤ ℚ ℚ (fun i => Fin (e i) → N i)).trans
      (LinearEquiv.piCongrRight fun i =>
        TensorProduct.piRight ℤ ℚ ℚ (fun _ : Fin (e i) => N i)))

theorem stackedRationalPoints_one (x : G) (i : I) (c : Fin (e i)) :
    stackedRationalPoints e f g d hd h k ((1 : ℚ) ⊗ₜ[ℤ] x) i c =
      (1 : ℚ) ⊗ₜ[ℤ] f x i c := rfl

end
end Q484.Curve

