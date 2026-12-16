import Mathlib

namespace Q484.Criterion

open Finset
open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- Lift a kernel witness modulo the intersection by subtracting its projection.
Here I is the common subspace and W is the original space. -/
theorem lift_projection_kernel (W I : Submodule K V) (hI : I ≤ W)
    (p : V →ₗ[K] V) (hp : ∀ z ∈ I, p z = z)
    (x : V) (hx : x ∈ W) (hne : x ∉ I) (hpx : p x ∈ I) :
    ∃ z ∈ W, z ≠ 0 ∧ p z = 0 := by
  refine ⟨x - p x, W.sub_mem hx (hI hpx), ?_, ?_⟩
  · intro hz
    exact hne ((sub_eq_zero.mp hz).symm ▸ hpx : x ∈ I)
  · rw [map_sub, hp _ hpx, sub_self]

/-- Specify a linear map by its restriction and its last column. -/
def lastColumnEquiv : ((U →ₗ[K] V) × V) ≃ (U × K →ₗ[K] V) where
  toFun a := {
    toFun := fun x => a.1 x.1 + x.2 • a.2
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
      abel
    map_smul' := by
      intro c x
      simp [smul_add, smul_smul] }
  invFun f := (f.comp (LinearMap.inl K U K), f (0, 1))
  left_inv a := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change a.1 x + (0 : K) • a.2 = a.1 x
      simp
    · change a.1 0 + (1 : K) • a.2 = a.2
      simp
  right_inv f := by
    apply LinearMap.ext
    rintro ⟨x, c⟩
    change f (x, 0) + c • f (0, 1) = f (x, c)
    rw [← map_smul, ← map_add]
    simp

variable [Fintype U] [Fintype V] [Fintype K]

/-- Given the first columns, at least |U| last columns give a singular map.
If the restriction is injective use its image, otherwise every column works. -/
theorem singular_last_columns (f : U →ₗ[K] V)
    (hsize : Fintype.card V = Fintype.card K * Fintype.card U) :
    Fintype.card U ≤ (univ.filter (fun v : V =>
      ¬ Function.Injective (lastColumnEquiv (f, v)))).card := by
  by_cases hf : Function.Injective f
  · rw [← card_univ]
    apply card_le_card_of_injOn f
    · intro x _
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun hinj => ?_⟩
      have he : (x, (0 : K)) = (0, 1) := by
        apply hinj
        change f x + (0 : K) • f x = f 0 + (1 : K) • f x
        simp
      exact zero_ne_one (congrArg Prod.snd he : (0 : K) = 1)
    · exact hf.injOn
  · have hall : ∀ v : V, ¬ Function.Injective (lastColumnEquiv (f, v)) := by
      intro v hi
      apply hf
      intro x y he
      have hxy : (x, (0 : K)) = (y, 0) := by
        apply hi
        change f x + (0 : K) • v = f y + (0 : K) • v
        rw [he]
      exact congrArg Prod.fst hxy
    rw [filter_true_of_mem (fun v _ => hall v), card_univ, hsize]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos

/-- Finite square maps of positive dimension are singular with probability
at least 1/|K|, in coordinates splitting off a single domain basis vector. -/
theorem singular_fraction [Fintype (U →ₗ[K] V)] [Fintype (U × K →ₗ[K] V)]
    (hsize : Fintype.card V = Fintype.card K * Fintype.card U) :
    Fintype.card (U × K →ₗ[K] V) ≤ Fintype.card K *
      (univ.filter (fun f : U × K →ₗ[K] V => ¬ Function.Injective f)).card := by
  let e : ((U →ₗ[K] V) × V) ≃ (U × K →ₗ[K] V) := lastColumnEquiv
  have h := sum_le_sum (s := (univ : Finset (U →ₗ[K] V)))
    (fun f _ => singular_last_columns f hsize)
  rw [sum_const, smul_eq_mul, card_univ] at h
  simp only [card_filter] at h
  rw [← Fintype.sum_prod_type'] at h
  have ht := Equiv.sum_comp e (fun f => if ¬ Function.Injective f then (1 : ℕ) else 0)
  rw [← Fintype.card_congr e, Fintype.card_prod, hsize, mul_left_comm, card_filter, ← ht]
  exact Nat.mul_le_mul_left _ h

end Q484.Criterion
