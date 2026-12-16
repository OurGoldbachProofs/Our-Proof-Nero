import Mathlib

namespace Q484.Curve

/-- The rational augmentation representation used in §12. -/
def sumZeroFive : Submodule ℚ (Fin 5 → ℚ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x + y) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, (a • x) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]

def centeredFive (j : Fin 5) : sumZeroFive :=
  ⟨fun i => (if j = i then (1 : ℚ) else 0) - 1 / 5, by
    change (∑ i : Fin 5, ((if j = i then (1 : ℚ) else 0) - 1 / 5)) = 0
    rw [Finset.sum_sub_distrib]
    norm_num⟩

theorem centeredFive_expand (x : sumZeroFive) :
    ∑ j : Fin 5, x.val j • centeredFive j = x := by
  have hx : ∑ j, x.val j = 0 := x.property
  apply Subtype.ext
  change sumZeroFive.subtype (∑ j : Fin 5, x.val j • centeredFive j) = x.val
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, map_smul, Submodule.subtype_apply, Pi.smul_apply,
    smul_eq_mul, centeredFive, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [hx, mul_ite]

/-- Both orbits on ordered pairs are determined by equality of the entries. -/
theorem invariantFive_entries (M : Matrix (Fin 5) (Fin 5) ℚ)
    (h : ∀ (p : Equiv.Perm (Fin 5)) i j, M (p i) (p j) = M i j)
    (i j : Fin 5) :
    M i j = if i = j then M 0 0 else M 0 1 := by
  split
  next hij =>
      subst j
      simpa using h (Equiv.swap 0 i) 0 0
  next hij =>
      let p := Equiv.swap (0 : Fin 5) i
      have hp : p 0 = i := by simp [p]
      have hn : i ≠ p 1 := by
        rw [← hp]
        exact fun he => (by decide : (0 : Fin 5) ≠ 1) (p.injective he)
      have hf : Equiv.swap (p 1) j i = i := Equiv.swap_apply_of_ne_of_ne hn hij
      have hs := h (Equiv.swap (p 1) j) i (p 1)
      rw [hf, Equiv.swap_apply_left] at hs
      have ht := h p 0 1
      rw [hp] at ht
      exact hs.trans ht

/-- §12, lines 4585–4587. Equivariance on the augmentation space alone
suffices. Centering the coordinate vectors gives the extension matrix. -/
theorem sumZero_commutant_scalar (f : sumZeroFive →ₗ[ℚ] (Fin 5 → ℚ))
    (h : ∀ (p : Equiv.Perm (Fin 5)) (x y : sumZeroFive),
      (∀ i, y.val (p i) = x.val i) → ∀ i, f y (p i) = f x i) :
    ∃ a : ℚ, ∀ x : sumZeroFive, f x = a • x.val := by
  let M : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => f (centeredFive j) i
  have hi : ∀ (p : Equiv.Perm (Fin 5)) i j, M (p i) (p j) = M i j := by
    intro p i j
    refine h p (centeredFive j) (centeredFive (p j)) ?_ i
    intro k
    simp [centeredFive]
  refine ⟨M 0 0 - M 0 1, ?_⟩
  intro x
  have hx : ∑ j, x.val j = 0 := x.property
  funext i
  have he := congrArg f (centeredFive_expand x)
  rw [map_sum] at he
  rw [← he, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ j, x.val j * M i j) = (M 0 0 - M 0 1) * x.val i
  calc
    _ = ∑ j, ((if i = j then x.val j * (M 0 0 - M 0 1) else 0) +
        x.val j * M 0 1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [invariantFive_entries M hi i j]
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hx]
      simp [mul_comm]

end Q484.Curve
