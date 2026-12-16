import Q484.Crystal.TraceEndScalar
import Q484.Crystal.TraceRestrict
import Q484.Crystal.TraceFinitePull
import Q484.Crystal.FrobPullEval

namespace Q484.Crystal
open WeierstrassCurve.Affine

set_option maxHeartbeats 1400000 in
theorem trace_frob_scalar {L O : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Ring O] [Module.Free ℤ O] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (S : WeierstrassCurve.Affine L) [S.IsElliptic] [CharP S.FunctionField p]
    [DecidableEq S.FunctionField] (B : TraceAtlas S) :
    let V := S.map (frobeniusEquiv L p).toRingHom
    ∀ [DecidableEq V.FunctionField] (A : TraceAtlas V)
    (π : V.Point →+ S.Point) [Finite π.ker]
    (pull : S.FunctionField →ₐ[L] V.FunctionField),
    (letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker) →
    tracePullEval A π pull →
    (∀ P, curvePointEquiv S (frobeniusEquiv L p) (π P) = p • P) →
    (∀ (δ : S.Point →+ V.Point) (ψ : V.FunctionField →ₐ[L] S.FunctionField),
      tracePullEval B δ ψ → (letI := ψ.toRingHom.toAlgebra;
      Algebra.IsSeparable V.FunctionField S.FunctionField →
      Field.finSepDegree V.FunctionField S.FunctionField = Nat.card δ.ker)) →
    (∀ d, 0 < d → ¬ TraceSep S V d) →
    Nat.card {x : V.Point // p • x = 0} = p →
    ∀ (ρ : O →+* AddMonoid.End V.Point), Function.Injective ρ →
    (∀ x, x ≠ 0 → Finite (ρ x).ker ∧
      ∃ f : V.FunctionField →ₐ[L] V.FunctionField, tracePullEval A (ρ x) f) →
    (∀ (y : V.Point →+ V.Point) (g : V.FunctionField →ₐ[L] V.FunctionField),
      tracePullEval A y g → ∃ z, ρ z = y) →
    ∀ x : O, ∃ m : ℤ, x = (m : O) := by
  intro V _ A π _ pull degree ev fv fiber noSep ordinary ρ faithful rational extend x
  obtain ⟨t,ht⟩ := trace_torsion_generator p ordinary
  refine trace_end_scalar p A B π pull degree ev (curvePointEquiv S (frobeniusEquiv L p))
    (relativeFrobPull S p) (relative_frob_pull_eval S p B) fv ?_ fiber noSep
    (traceRestrict p ρ) t ht ρ faithful (trace_restrict_kill p ρ) rational extend x
  intro ψ hs
  exact (relative_frob_pull_factor S p ψ (trace_finite_pull S V ψ) hs).exists

end Q484.Crystal
