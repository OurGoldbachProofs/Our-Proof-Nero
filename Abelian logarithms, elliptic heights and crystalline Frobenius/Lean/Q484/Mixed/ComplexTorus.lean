import Mathlib

noncomputable section
namespace Q484.Mixed

variable {ι : Type*}

private theorem torus_ext {x y : Additive (ι → ℂˣ)}
    (h : ∀ i, (x.toMul i : ℂ) = (y.toMul i : ℂ)) : x = y :=
  congrArg Additive.ofMul (funext fun i => Units.ext (h i))

/-- Coordinatewise exponential to the complex points of a split torus. -/
def complexTorusExp : (ι → ℂ) →+ Additive (ι → ℂˣ) where
  toFun z := Additive.ofMul (fun i => Units.mk0 (Complex.exp (z i)) (Complex.exp_ne_zero _))
  map_zero' := by
    apply torus_ext
    intro i

    exact Complex.exp_zero
  map_add' := by
    intro x y
    apply torus_ext
    intro i

    exact Complex.exp_add (x i) (y i)

theorem complexTorusExp_onto : Function.Surjective (complexTorusExp (ι := ι)) := by
  intro y
  refine ⟨fun i => Complex.log (y.toMul i : ℂ), ?_⟩

  apply torus_ext
  intro i

  exact Complex.exp_log (y.toMul i).ne_zero

theorem complexTorusExp_kernel (z : ι → ℂ) :
    complexTorusExp z = 0 ↔
      ∀ i, ∃ a : ℤ, z i = (a : ℂ) * (2 * Real.pi * Complex.I) := by
  constructor
  · intro h i
    apply Complex.exp_eq_one_iff.mp
    exact congrArg (fun y : Additive (ι → ℂˣ) => (y.toMul i : ℂ)) h
  · intro h
    unfold complexTorusExp
    apply torus_ext
    intro i

    exact Complex.exp_eq_one_iff.mpr (h i)

theorem complexTorusPeriod_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def complexTorusFrame : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun z i := z i * (2 * Real.pi * Complex.I)
  invFun z i := z i / (2 * Real.pi * Complex.I)
  left_inv z := funext fun i => mul_div_cancel_right₀ (z i) complexTorusPeriod_ne
  right_inv z := funext fun i => div_mul_cancel₀ (z i) complexTorusPeriod_ne
  map_add' x y := funext fun i => add_mul (x i) (y i) _
  map_smul' c x := funext fun i => mul_assoc c (x i) _

theorem complexTorusExp_ker (z : ι → ℂ) :
    complexTorusExp (complexTorusFrame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a := by
  rw [complexTorusExp_kernel]
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, mul_right_cancel₀ complexTorusPeriod_ne ha⟩
  · intro h i
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, congrArg (fun x : ℂ => x * (2 * Real.pi * Complex.I)) ha⟩



variable {I T A : Type*} [AddCommGroup A]

/-- The abelian exponential is already in period coordinates. -/
def complexProductExp (expA : (I → ℂ) →+ A) :
    ((I ⊕ T) → ℂ) →+ A × Additive (T → ℂˣ) where
  toFun z := (expA (fun i => z (.inl i)),
    complexTorusExp (complexTorusFrame (fun t => z (.inr t))))
  map_zero' := by
    change (expA 0, complexTorusExp (complexTorusFrame (0 : T → ℂ))) = 0
    rw [map_zero expA, map_zero complexTorusFrame, map_zero complexTorusExp]
    rfl
  map_add' x y := by
    change (expA ((x ∘ Sum.inl) + (y ∘ Sum.inl)),
      complexTorusExp (complexTorusFrame ((x ∘ Sum.inr) + (y ∘ Sum.inr)))) = _
    rw [map_add expA, map_add complexTorusFrame, map_add complexTorusExp]
    rfl

theorem complexProductExp_onto (expA : (I → ℂ) →+ A) (onto : Function.Surjective expA) :
    Function.Surjective (complexProductExp (T := T) expA) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := onto a
  obtain ⟨y, hy⟩ := complexTorusExp_onto b
  refine ⟨Sum.elim x (complexTorusFrame.symm y), ?_⟩
  change (expA x, complexTorusExp (complexTorusFrame (complexTorusFrame.symm y))) = (a, b)
  rw [hx, LinearEquiv.apply_symm_apply, hy]

theorem complexProductExp_ker (expA : (I → ℂ) →+ A)
    (ker : ∀ z : I → ℂ, expA z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (z : (I ⊕ T) → ℂ) :
    complexProductExp expA z = 0 ↔ ∀ j, ∃ a : ℤ, z j = a := by
  constructor
  · intro h j
    cases j with
    | inl i => exact (ker (z ∘ Sum.inl)).mp (congrArg Prod.fst h) i
    | inr t => exact (complexTorusExp_ker (z ∘ Sum.inr)).mp (congrArg Prod.snd h) t
  · intro h
    exact Prod.ext ((ker (z ∘ Sum.inl)).mpr fun i => h (.inl i))
      ((complexTorusExp_ker (z ∘ Sum.inr)).mpr fun t => h (.inr t))

end Q484.Mixed
