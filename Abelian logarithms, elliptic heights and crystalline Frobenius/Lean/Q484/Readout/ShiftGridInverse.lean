import Q484.Readout.ShiftDualGrid


namespace Q484.Readout
noncomputable section
open scoped Fin.CommRing
variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem shiftGridMatrix_inverse :
    ∃ D : Matrix (Fin d) (Fin d) (ZMod N), D * shiftGridMatrix label hi ho Q hf g h = 1 ∧
      shiftGridMatrix label hi ho Q hf g h * D = 1 := by
  let T := shiftTransport label hi ho Q hf g h
  let A := T.toAddMonoidHom.toZModLinearMap N
  let B := T.symm.toAddMonoidHom.toZModLinearMap N
  have ha : shiftGridMatrix label hi ho Q hf g h = LinearMap.toMatrix' A := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hl : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.symm_apply_apply x
  have hr : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.apply_symm_apply x
  refine ⟨LinearMap.toMatrix' B, ?_, ?_⟩
  · rw [ha, ← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [ha, ← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

end
end Q484.Readout

