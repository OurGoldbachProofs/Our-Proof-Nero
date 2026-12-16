import Q484.Height.VectorTorsion

namespace Q484.Height
noncomputable section

variable {A : Type*} [AddCommGroup A] (N : ℕ)
  (π : ℤ × ℤ →+ killedBy N A) (surj : Function.Surjective π)
  (ker : ∀ z : ℤ × ℤ, π z = 0 ↔ ∃ w : ℤ × ℤ, z = N • w)

private def bettiReduction : ℤ × ℤ →+ ZMod N × ZMod N where
  toFun z := (z.1, z.2)
  map_zero' := by simp
  map_add' x y := by simp

include ker in
private theorem bettiReduction_eq (x y : ℤ × ℤ) :
    π x = π y ↔ bettiReduction N x = bettiReduction N y := by
  rw [← sub_eq_zero, ← map_sub, ker, ← sub_eq_zero, ← map_sub]
  generalize x - y = z
  change (∃ w : ℤ × ℤ, z = N • w) ↔ ((z.1 : ZMod N), (z.2 : ZMod N)) = (0, 0)
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.1, nsmul_eq_mul _ _⟩, ⟨w.2, nsmul_eq_mul _ _⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext (ha.trans (nsmul_eq_mul N a).symm)
      (hb.trans (nsmul_eq_mul N b).symm)⟩

/-- The torsion coordinates furnished by a Betti lattice presentation. -/
def bettiBasis : killedBy N A ≃+ (ZMod N × ZMod N) := by
  let s := Function.surjInv surj
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq surj
  let f : killedBy N A → ZMod N × ZMod N := fun x => bettiReduction N (s x)
  have hf (z : ℤ × ℤ) : f (π z) = bettiReduction N z :=
    (bettiReduction_eq N π ker _ _).mp (hs (π z))
  refine { toFun := f
           invFun := fun v => π ((ZMod.cast v.1 : ℤ), (ZMod.cast v.2 : ℤ))
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_ }
  · intro x
    obtain ⟨z, rfl⟩ := surj x
    rw [hf, bettiReduction_eq N π ker]
    simp [bettiReduction, ZMod.intCast_zmod_cast]
  · intro v
    rw [hf]
    simp [bettiReduction, ZMod.intCast_zmod_cast]
  · intro x y
    obtain ⟨z, rfl⟩ := surj x
    obtain ⟨w, rfl⟩ := surj y
    rw [← map_add, hf, hf, hf, map_add]

theorem bettiBasis_apply (z : ℤ × ℤ) :
    bettiBasis N π surj ker (π z) = ((z.1 : ZMod N), (z.2 : ZMod N)) :=
  (bettiReduction_eq N π ker _ z).mp (Function.surjInv_eq surj (π z))

theorem bettiBasis_symm_fst : (bettiBasis N π surj ker).symm (1,0) = π (1,0) := by
  apply (bettiBasis N π surj ker).injective
  rw [AddEquiv.apply_symm_apply, bettiBasis_apply]
  simp

theorem bettiBasis_symm_snd : (bettiBasis N π surj ker).symm (0,1) = π (0,1) := by
  apply (bettiBasis N π surj ker).injective
  rw [AddEquiv.apply_symm_apply, bettiBasis_apply]
  simp

end
end Q484.Height
