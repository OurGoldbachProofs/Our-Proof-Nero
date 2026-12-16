import Q484.Height.WeierstrassKernel

namespace Q484.Height
noncomputable section
variable {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L] (N : ℕ)

abbrev weierstrassKernelUnits :
    DistribMulAction (weierstrassKernel E L N) (Additive Lˣ) where
  smul g := (Units.map g.val.toAlgHom.toRingHom.toMonoidHom).toAdditive
  one_smul u := by
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  mul_smul g h u := by
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  smul_zero g := map_zero (Units.map g.val.toAlgHom.toRingHom.toMonoidHom).toAdditive
  smul_add g := map_add (Units.map g.val.toAlgHom.toRingHom.toMonoidHom).toAdditive

theorem weierstrassKernelUnits_apply (g : weierstrassKernel E L N) (u : Additive Lˣ) :
    letI := weierstrassKernelUnits E L N
    ((g • u).toMul : L) = g.val (u.toMul : L) := rfl

end
end Q484.Height
