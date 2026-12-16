import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [IsAlgClosed L] [Field U] [Algebra L U]

private theorem trace_residue_lift (L A : Type*) [Field L] [IsAlgClosed L]
    [Field A] [Algebra L A] [Module.Finite L A] : Nonempty (A →ₐ[L] L) :=
  ⟨IsAlgClosed.lift⟩

theorem trace_affine_support (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (R : Subalgebra L U) (u v : R)
    (hR : R = Algebra.adjoin L ({(u : U), (v : U)} : Set U))
    (src : (v : U)^2 + algebraMap L U V.a₁*(u : U)*(v : U) + algebraMap L U V.a₃*(v : U) =
      (u : U)^3 + algebraMap L U V.a₂*(u : U)^2 + algebraMap L U V.a₄*(u : U) + algebraMap L U V.a₆)
    (m : Ideal R) (hm : m.IsMaximal) :
    ∃ f : R →ₐ[L] L, (∀ a : R, a ∈ m ↔ f a = 0) ∧ V.Nonsingular (f u) (f v) := by
  classical
  have hfg : R.FG := by
    refine ⟨{(u : U), (v : U)}, ?_⟩
    simpa using hR.symm
  have hft : Algebra.FiniteType L R := R.fg_iff_finiteType.mp hfg
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have hfin : Module.Finite L (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing L _
  obtain ⟨φ⟩ := trace_residue_lift L (R ⧸ m)
  let f := φ.comp (Ideal.Quotient.mkₐ L m)
  refine ⟨f, ?_, ?_⟩
  · intro a
    change a ∈ m ↔ φ (Ideal.Quotient.mk m a) = 0
    rw [← map_zero φ]
    exact Ideal.Quotient.eq_zero_iff_mem.symm.trans
      (show Function.Injective φ from φ.injective).eq_iff.symm
  · have e : v^2 + algebraMap L R V.a₁*u*v + algebraMap L R V.a₃*v =
        u^3 + algebraMap L R V.a₂*u^2 + algebraMap L R V.a₄*u + algebraMap L R V.a₆ :=
      Subtype.ext src
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simpa using congrArg f e

end Q484.Crystal
