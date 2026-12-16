import Q473Plus.WordExponential
namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge
variable {p : ℕ} [Fact p.Prime] {I X G V : Type*} [AddCommGroup X]
    [Fintype I] [DecidableEq I] [Group G] [DistribMulAction G X] [AddCommGroup V]

theorem trivial_first_layer (E : LayerCoordinates p I X) (g : (I → ℤ_[p]) ≃+ V)
    (σ : G) (tr : ∀ x, ∃ y, g ((LayerCoordinates.representation G E σ).val.transpose.mulVec x) -
        g x = p • y) (x : killedBy X p 1) : σ • x.val = x.val := by
  let M := (LayerCoordinates.representation G E σ).val
  have reduced : M.map (PadicInt.toZModPow 1) = 1 := by
    ext i j
    obtain ⟨y,hy⟩ := tr (Pi.single i 1)
    have e := congrArg (fun v => g.symm v j) hy
    change g.symm (g (M.transpose.mulVec (Pi.single i 1)) - g (Pi.single i 1)) j =
      g.symm (p • y) j at e
    rw [map_sub,g.symm_apply_apply,g.symm_apply_apply,map_nsmul,Matrix.mulVec_single_one] at e
    have d := congrArg (PadicInt.toZModPow 1) e
    have hp : (p : ZMod (p^1)) = 0 := by rw [pow_one];simp
    simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul,
      nsmul_eq_mul,map_mul,map_natCast,hp,zero_mul,sub_eq_zero] at d
    change PadicInt.toZModPow 1 (M i j) = PadicInt.toZModPow 1 ((Pi.single i 1 : I → ℤ_[p]) j) at d
    rw [Matrix.map_apply,d]
    by_cases h : i = j
    · subst j; simp
    · simp [Pi.single_apply,Matrix.one_apply,h,Ne.symm h]
  let y : killedBy X p 1 := ⟨σ • x.val,by
    change p^1 • (σ • x.val) = 0
    rw [← smul_comm σ,show p^1 • x.val = 0 from x.property,smul_zero]⟩
  have e := LayerCoordinates.representation_apply G E 1 (by decide) σ x y rfl
  change (M.map (PadicInt.toZModPow 1)).mulVec _ = _ at e
  rw [reduced,Matrix.one_mulVec] at e
  exact congrArg Subtype.val ((E.coord 1 (by decide)).injective e.symm)
end Q473Plus


