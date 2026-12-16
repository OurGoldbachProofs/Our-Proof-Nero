import Q484.MovingCompare.LatticeImage

namespace Q484.MovingCompare
open Q484.Stopping

theorem lattice_modulo {ι : Type} {W : Submodule ℚ (ι → ℚ)} {w : ℕ}
    (N : ℕ) [NeZero N] (r : (ι → ℤ) →ₗ[ℤ] lattice W)
    (hr : ∀ x : lattice W, r x.val = x) (v : Module.Basis (Fin w) ℤ (lattice W)) :
    ∃ p : (ι → ZMod N) →+ (Fin w → ZMod N),
      ∀ a, p (reduceIntegral N (latticeLift v a).val) = a := by
  let f : (ι → ℤ) →+ (Fin w → ZMod N) :=
    { toFun := fun x j => (v.repr (r x) j : ZMod N)
      map_zero' := by funext j; simp
      map_add' := by intros; funext j; simp }
  let lift : (ι → ZMod N) → (ι → ℤ) := fun a j => (a j).val
  have sectionEq (a : ι → ZMod N) : reduceIntegral N (lift a) = a := by
    funext j
    change (((a j).val : ℤ) : ZMod N) = a j
    simp
  have cancel (x : ι → ℤ) : f (lift (reduceIntegral N x)) = f x := by
    let z : lattice (⊤ : Submodule ℚ (ι → ℚ)) :=
      ⟨lift (reduceIntegral N x) - x, by
        change (fun j => (((lift (reduceIntegral N x) - x) j : ℤ) : ℚ)) ∈
          (⊤ : Submodule ℚ (ι → ℚ))
        simp⟩
    have hz : reduceIntegral N z.val = 0 := by
      change reduceIntegral N (lift (reduceIntegral N x) - x) = 0
      rw [map_sub, sectionEq, sub_self]
    obtain ⟨y,hy⟩ := lattice_divide (NeZero.pos N) z hz
    have he : lift (reduceIntegral N x) - x = (N : ℤ) • y.val :=
      congrArg Subtype.val hy
    apply sub_eq_zero.mp
    rw [← map_sub, he, map_zsmul]
    funext j
    simp [Pi.smul_apply, zsmul_eq_mul]
  let p : (ι → ZMod N) →+ (Fin w → ZMod N) :=
    { toFun := fun a => f (lift a)
      map_zero' := by simpa using cancel 0
      map_add' := by
        intro a b
        simpa only [map_add, sectionEq] using cancel (lift a + lift b) }
  refine ⟨p, fun a => ?_⟩
  change f (lift (reduceIntegral N (latticeLift v a).val)) = a
  rw [cancel]
  funext j
  change (v.repr (r (latticeLift v a).val) j : ZMod N) = a j
  rw [hr, latticeLift_repr]
  simp

end Q484.MovingCompare
