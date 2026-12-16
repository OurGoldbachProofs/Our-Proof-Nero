import Mathlib

namespace Q484.Mixed

variable {T R L : Type*} [DecidableEq T] [CommRing R] [CommRing L]

def torusAxis (i : T) (x : Rˣ) : T → Rˣ := fun j => if j = i then x else 1

@[simp] theorem torusAxis_one (i : T) : torusAxis i (1 : Rˣ) = 1 := by
  funext j
  simp [torusAxis]

theorem torusAxis_mul (i : T) (x y : Rˣ) :
    torusAxis i (x * y) = torusAxis i x * torusAxis i y := by
  funext j
  by_cases h : j = i <;> simp [torusAxis, h]

theorem torusAxis_natural {K : Type*} [CommRing K] [Algebra K R] [Algebra K L]
    (φ : R →ₐ[K] L) (i : T) (x : Rˣ) :
    (fun j => Units.map φ.toMonoidHom (torusAxis i x j)) =
      torusAxis i (Units.map φ.toMonoidHom x) := by
  funext j
  by_cases h : j = i <;> simp [torusAxis, h]

def torusAxisHom (i : T) : Additive Rˣ →+ Additive (T → Rˣ) where
  toFun x := Additive.ofMul (torusAxis i x.toMul)
  map_zero' := congrArg Additive.ofMul (torusAxis_one i)
  map_add' x y := congrArg Additive.ofMul (torusAxis_mul i x.toMul y.toMul)

theorem torusAxis_prod [Fintype T] (x : T → Rˣ) :
    (∏ i, torusAxis i (x i)) = x := by
  funext j
  rw [Finset.prod_apply, Finset.prod_eq_single j]
  · simp [torusAxis]
  · intro i _ hij
    simp [torusAxis, Ne.symm hij]
  · simp

theorem torus_axis_decomposition [Fintype T] (x : Additive (T → Rˣ)) :
    (∑ i, torusAxisHom i (Additive.ofMul (x.toMul i))) = x := by
  have aux (s : Finset T) :
      (∑ i ∈ s, torusAxisHom i (Additive.ofMul (x.toMul i))) =
        Additive.ofMul (∏ i ∈ s, torusAxis i (x.toMul i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ih]
      rfl
  rw [aux, torusAxis_prod]
  rfl

theorem torusAxis_zero [Fintype T] {A : Type*} [AddCommGroup A]
    (f : Additive (T → Rˣ) →+ A)
    (h : ∀ (i : T) (x : Rˣ), f (Additive.ofMul (torusAxis i x)) = 0) : f = 0 := by
  apply DFunLike.ext
  intro x
  change f x = 0
  rw [← torus_axis_decomposition x, map_sum]
  exact Finset.sum_eq_zero fun i _ => h i (x.toMul i)

end Q484.Mixed
