import Q473Plus.TateCoord

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [AddCommGroup X]

theorem tateCoord_surjective (E : LayerCoordinates p N X) : Function.Surjective (tateCoord E) := by
  intro x
  let b (n : ℕ) (hn : 0 < n) := (E.coord n hn).symm (fun i => PadicInt.toZModPow n (x i))
  let a : ℕ → X := fun n => if hn : 0 < n then (b n hn).val else 0
  have pos (n : ℕ) (hn : 0 < n) : a n = (b n hn).val := dite_eq_left hn
  have step (n : ℕ) : p • a (n+1) = a n := by
    rw [pos _ (Nat.succ_pos n)]
    by_cases hn : 0 < n
    · rw [pos _ hn]
      let y : killedBy X p n := ⟨p • (b (n+1) (Nat.succ_pos n)).val,by
        change p^n • (p • _) = 0
        rw [← mul_smul,← pow_succ]
        exact (b (n+1) (Nat.succ_pos n)).property⟩
      suffices h : y = b n hn from congrArg Subtype.val h
      apply (E.coord n hn).injective
      funext i
      rw [← E.compatible n (n+1) hn (Nat.le_succ n) (b (n+1) (Nat.succ_pos n)) y
        (by simp [y]) i]
      simp only [b,AddEquiv.apply_symm_apply]
      exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) (x i)
    · rw [Nat.eq_zero_of_not_pos hn]
      simpa [a] using (show p^(0+1) • (b 1 (by decide)).val = 0 from (b 1 (by decide)).property)
  let z : fullTate X p := ⟨a,by simp [a],step,rfl⟩
  refine ⟨z,?_⟩
  funext i
  apply padic_ext_positive
  intro n hn
  rw [tateCoord_spec E z n hn i,show component z n = b n hn from Subtype.ext (pos n hn)]
  simp [b]

noncomputable def tateCoordEquiv (E : LayerCoordinates p N X) : fullTate X p ≃+ (N → ℤ_[p]) :=
  AddEquiv.ofBijective (tateCoord E) ⟨tateCoord_injective E,tateCoord_surjective E⟩

end Q473Plus

