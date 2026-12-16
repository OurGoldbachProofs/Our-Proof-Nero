import Q484.Smooth.GlobalLabelEquiv

namespace Q484.Smooth
open Q484.Compression Q484.Corners
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {N d : ℕ} [NeZero N]
    (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (S : AddSubgroup ((α → Fin d) → ZMod N))

theorem globalFullLabel_image :
    globalFullLabel κ g '' (S : Set ((α → Fin d) → ZMod N)) =
      globalFullLabel 1 g '' (S : Set ((α → Fin d) → ZMod N)) := by
  let c := κ * κ⁻¹ ^ Fintype.card α
  have mul_mem (u : (ZMod N)ˣ) (l : (α → Fin d) → ZMod N) (hl : l ∈ S) :
      (fun k => (u : ZMod N) * l k) ∈ S := by
    have he : (fun k => (u : ZMod N) * l k) = u.val.val • l := by
      funext k
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [he]
    exact S.nsmul_mem hl _
  have hm (l : (α → Fin d) → ZMod N) :
      globalFullLabel κ g l = globalFullLabel 1 g (fun k => (c : ZMod N) * l k) := by
    funext t
    simp only [globalFullLabel, c, Units.val_mul, Units.val_pow_eq_pow_val,
      inv_one, Units.val_one, one_pow, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  apply Set.Subset.antisymm
  · rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,mul_mem c l hl,(hm l).symm⟩
  · rintro _ ⟨l,hl,rfl⟩
    refine ⟨_,mul_mem c⁻¹ l hl,?_⟩
    rw [hm]
    simp only [← mul_assoc, Units.mul_inv, one_mul]

end
end Q484.Smooth

