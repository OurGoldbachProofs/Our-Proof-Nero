import Mathlib

namespace Q484.Readout

theorem shiftUnitSet {ι : Type*} {N : ℕ}
    (S : AddSubgroup (ι → ZMod N)) (κ : (ZMod N)ˣ) :
    (fun y : ι → ZMod N => fun j => κ.val * y j) '' (S : Set (ι → ZMod N)) =
      (S : Set (ι → ZMod N)) := by
  have hm (a : ZMod N) (y : ι → ZMod N) (hy : y ∈ S) :
      (fun j => a * y j) ∈ S := by
    by_cases hN : N = 0
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      have he : (fun j => (k : ZMod N) * y j) = k • y := by
        funext j
        rw [Pi.smul_apply, zsmul_eq_mul]
      rw [he]
      exact S.zsmul_mem hy _
    · letI : NeZero N := ⟨hN⟩
      have he : (fun j => a * y j) = a.val • y := by
        funext j
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [he]
      exact S.nsmul_mem hy _
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hm κ.val y hy
  · intro y hy
    refine ⟨_, hm (κ⁻¹).val y hy, ?_⟩
    funext j
    simp [← mul_assoc]

end Q484.Readout

