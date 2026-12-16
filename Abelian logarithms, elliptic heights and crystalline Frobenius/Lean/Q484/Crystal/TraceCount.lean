import Q484.Crystal.TraceSepClosed
import Q484.Crystal.TraceTorsionCard
import Q484.Crystal.TraceMultiplyInsep

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {L : Type u} [Field L] [DecidableEq L] (p : ℕ)

/-- Prime-to-characteristic torsion count, Milne 1986b, Remark 8.4. -/
def TraceTorsionCount : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] [IsSepClosed F] [CharP F p],
    ∀ (E : WeierstrassCurve F) [E.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      Nat.card {x : E.toAffine.Point // d • x = 0} = d^2

variable [CharP L p] [IsAlgClosed L]

theorem trace_count_descent {k : Type*} [Field k] [Algebra k L]
    (count : TraceTorsionCount.{u} p) (j : L) :
    let K := (separableClosure (IntermediateField.adjoin k {j}) L).toSubfield
    ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q := by
  classical
  intro K
  haveI : IsSepClosed K := trace_sep_closed k j
  exact trace_torsion_of_card K p (count K) (count L)

theorem trace_count_multiplication (count : TraceTorsionCount.{u} p)
    (S : Affine L) [S.IsElliptic]
    (degree : ∀ [DecidableEq S.FunctionField] (A : TraceAtlas S) (d : ℕ), 0 < d →
      ∀ (m : S.Point →+ S.Point), (∀ P, m P = d • P) →
      ∀ (f : S.FunctionField →ₐ[L] S.FunctionField), tracePullEval A m f →
      @Module.finrank S.FunctionField S.FunctionField _ _ f.toRingHom.toAlgebra.toModule = d^2) :
    TraceMultiplyDegree p S := by
  intro inst A d hd m hm
  refine ⟨?_,degree A d hd m hm⟩
  intro hp
  have eq : (m.ker : Set S.Point) = {x | d • x = 0} := by
    ext x
    change m x = 0 ↔ d • x = 0
    rw [hm]
  change Nat.card ↥(m.ker : Set S.Point) = d*d
  rw [eq,← pow_two]
  exact count L S d hd hp

end Q484.Crystal
