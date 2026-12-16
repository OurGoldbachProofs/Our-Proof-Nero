import Q473Plus.PlanePull

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix

variable {p : ℕ} [Fact p.Prime] {I X : Type*} [AddCommGroup X]
    [Fintype I] [DecidableEq I]

noncomputable def modOne (p : ℕ) : ZMod (p^1) ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

theorem modOne_reduction (z : ℤ_[p]) :
    modOne p (PadicInt.toZModPow 1 z) = PadicInt.toZMod z := by
  let m := (PadicInt.toZMod z).val
  have h : PadicInt.toZMod (m : ℤ_[p]) = PadicInt.toZMod z := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have eq : PadicInt.toZModPow 1 z = PadicInt.toZModPow 1 (m : ℤ_[p]) := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one,
      ← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,h,sub_self]
  rw [eq,map_natCast,map_natCast,← h,map_natCast]

noncomputable def residueCoords (E : LayerCoordinates p I X) :
    killedBy X p 1 ≃+ (I → ZMod p) :=
  (E.coord 1 (by decide)).trans (AddEquiv.piCongrRight fun _ => (modOne p).toAddEquiv)

theorem residue_pair (E : LayerCoordinates p I X) (v : I → ℤ_[p]) (x : killedBy X p 1) :
    levelPair E 1 (by decide) v x = 0 ↔
    dotProduct (residueCoords E x) (fun i => PadicInt.toZMod (v i)) = 0 := by
  rw [← (modOne p).injective.eq_iff, map_zero]
  unfold levelPair
  rw [map_sum,dotProduct_comm]
  simp only [map_mul,modOne_reduction,dotProduct]
  rfl

end Q473Plus
