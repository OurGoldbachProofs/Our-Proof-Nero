import Mathlib

namespace Q484.Curve

theorem division_pi_onto {ι : Type*} {R : Type*} [Finite ι] [Ring R]
    {F : Type*} [Field F] {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra F (B i)]
    (φ : R →+* (∀ i, B i))
    (onto : ∀ i, Function.Surjective (fun x => φ x i))
    (scalars : ∀ f : ι → F, ∃ x, ∀ i, φ x i = algebraMap F (B i) (f i)) :
    Function.Surjective φ := by
  classical
  letI := Fintype.ofFinite ι
  intro y
  choose a ha using fun i => onto i (y i)
  choose e he using fun i => scalars (fun j => if i = j then 1 else 0)
  refine ⟨∑ i, e i * a i, ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [map_mul, Pi.mul_apply, he]
    simpa using ha j
  · intro i _ hij
    rw [map_mul, Pi.mul_apply, he]
    simp [hij]
  · simp

end Q484.Curve
