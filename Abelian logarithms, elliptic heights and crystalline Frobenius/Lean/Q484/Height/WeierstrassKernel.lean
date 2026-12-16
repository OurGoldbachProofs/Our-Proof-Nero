import Q484.Height.WeierstrassAction
import Q484.Height.VectorTorsion

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L] (N : ℕ)

def weierstrassKernel : Subgroup (L ≃ₐ[K] L) :=
  letI := weierstrassAction E L
  { carrier := {g | ∀ P : killedBy N (Point (E.baseChange L)), g • P.val = P.val}
    one_mem' := fun P => one_smul _ _
    mul_mem' := by
      intro g h hg hh P
      rw [mul_smul, hh P, hg P]
    inv_mem' := by
      intro g hg P
      exact (inv_smul_eq_iff.mpr (hg P).symm) }

abbrev weierstrassKernelAction :
    DistribMulAction (weierstrassKernel E L N) (Point (E.baseChange L)) :=
  letI := weierstrassAction E L
  { smul := fun g P => g.val • P
    one_smul := fun P => one_smul (L ≃ₐ[K] L) P
    mul_smul := fun g h P => mul_smul g.val h.val P
    smul_zero := fun g => smul_zero g.val
    smul_add := fun g P Q => smul_add g.val P Q }

theorem weierstrassKernel_torsion (P : killedBy N (Point (E.baseChange L)))
    (g : weierstrassKernel E L N) :
    letI := weierstrassKernelAction E L N
    g • P.val = P.val :=
  g.property P

theorem weierstrassKernel_base [DecidableEq K] (P : E.Point)
    (g : weierstrassKernel E L N) :
    letI := weierstrassKernelAction E L N
    g • weierstrassBasePoint E L P = weierstrassBasePoint E L P :=
  weierstrassBasePoint_fixed E L P g.val

end
end Q484.Height
