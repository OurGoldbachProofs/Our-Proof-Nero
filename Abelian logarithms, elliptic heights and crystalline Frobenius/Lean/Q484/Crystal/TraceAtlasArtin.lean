import Q484.Crystal.TraceAtlasFaithful
import Q484.Crystal.TraceArtinKernel

namespace Q484.Crystal
open WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L]
  {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]
  [DecidableEq V.FunctionField] [DecidableEq S.FunctionField] [DecidableEq W.FunctionField]

set_option maxHeartbeats 650000 in
theorem TraceAtlas.fixed_pull (A : TraceAtlas V) (B : TraceAtlas S)
    (π : V.Point →+ S.Point) (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (homX : ∀ P, A.τ P (pull (traceGenericX S)) = pull (B.τ (π P) (traceGenericX S)))
    (homY : ∀ P, A.τ P (pull (traceGenericY S)) = pull (B.τ (π P) (traceGenericY S)))
    (P : V.Point) (hp : π P = 0) (z : S.FunctionField) :
    A.τ P (pull z) = pull z := by
  have e := trace_generic_ext S ((A.τ P).comp pull) (pull.comp (B.τ (π P)))
    (homX P) (homY P)
  rw [hp, B.zero] at e
  exact DFunLike.congr_fun e z

set_option maxHeartbeats 1000000 in
theorem TraceAtlas.artin_factor (A : TraceAtlas V) (B : TraceAtlas S) (C : TraceAtlas W)
    (π : V.Point →+ S.Point) [Finite π.ker]
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (homX : ∀ P, A.τ P (pull (traceGenericX S)) = pull (B.τ (π P) (traceGenericX S)))
    (homY : ∀ P, A.τ P (pull (traceGenericY S)) = pull (B.τ (π P) (traceGenericY S)))
    (φ : V.Point →+ W.Point) (kill : ∀ P, π P = 0 → φ P = 0)
    (f : W.FunctionField →ₐ[L] V.FunctionField)
    (fx : ∀ P, A.τ P (f (traceGenericX W)) = f (C.τ (φ P) (traceGenericX W)))
    (fy : ∀ P, A.τ P (f (traceGenericY W)) = f (C.τ (φ P) (traceGenericY W))) :
    ∃! ψ : W.FunctionField →ₐ[L] S.FunctionField, ∀ z, pull (ψ z) = f z := by
  let H := Multiplicative π.ker
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨act, comm, faithful, sm⟩ := A.subgroup_action π.ker
  let : Algebra S.FunctionField V.FunctionField := pull.toRingHom.toAlgebra
  have : IsScalarTower L S.FunctionField V.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (pull.commutes a).symm
  have : Algebra.IsSeparable S.FunctionField V.FunctionField := degree.1
  have hd : Module.finrank S.FunctionField V.FunctionField = Fintype.card H := by
    rw [← Field.finSepDegree_eq_finrank_of_isSeparable, ← Nat.card_eq_fintype_card]
    exact degree.2.trans (Nat.card_congr Multiplicative.ofAdd)
  have : Module.Finite S.FunctionField V.FunctionField :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; exact Fintype.card_pos)
  have : SMulCommClass H S.FunctionField V.FunctionField := by
    constructor
    intro a z y
    rw [Algebra.smul_def z y, Algebra.smul_def z (a • y), smul_mul']
    exact congrArg (fun x => x * (a • y)) ((sm a (pull z)).trans
      (A.fixed_pull B π pull homX homY _ a.toAdd.property z))
  refine trace_artin_factor (M := S.FunctionField) H hd f ?_
  intro a z
  exact (sm a (f z)).trans (A.fixed_pull C φ f fx fy _ (kill _ a.toAdd.property) z)

end Q484.Crystal
