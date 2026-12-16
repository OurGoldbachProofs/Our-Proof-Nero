import Q484.Crystal.TraceGeometricScalar

namespace Q484.Crystal
open WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L] (p : ℕ) [Fact p.Prime]

def TraceMultiplyDegree (S : Affine L) [S.IsElliptic] : Prop :=
  ∀ [DecidableEq S.FunctionField] (A : TraceAtlas S) (d : ℕ), 0 < d →
  ∀ (m : S.Point →+ S.Point), (∀ P, m P = d • P) →
    (¬ p ∣ d → Nat.card m.ker = d*d) ∧
    ∀ (f : S.FunctionField →ₐ[L] S.FunctionField), tracePullEval A m f →
    letI := f.toRingHom.toAlgebra
    letI := Algebra.toModule (R := S.FunctionField) (A := S.FunctionField)
    Module.finrank S.FunctionField S.FunctionField = d^2

private theorem trace_sep_degree_contra {M U : Type*} [Field M] [Field U] [Algebra M U]
    (deg : Module.finrank M U = p^2)
    (fib : Algebra.IsSeparable M U → Field.finSepDegree M U = p) :
    ¬ Algebra.IsSeparable M U := by
  intro hs
  have eq := fib hs
  rw [Field.finSepDegree_eq_finrank_of_isSeparable,deg,pow_two] at eq
  have hp := (Fact.out : p.Prime).one_lt
  exact (ne_of_gt (by simpa using Nat.mul_lt_mul_of_pos_left hp (Nat.zero_lt_of_lt hp))) eq

theorem trace_multiply_insep (S : Affine L) [S.IsElliptic]
    (ordinary : Nat.card {x : S.Point // p • x = 0} = p)
    (fiber : TraceFiberLaw S S) (deg : TraceMultiplyDegree p S) :
    TraceMultiplication p S := by
  intro inst A d hd m hm
  obtain ⟨hk,hdeg⟩ := deg A d hd m hm
  refine ⟨hk, fun f ev => ⟨hdeg f ev, ?_⟩⟩
  intro e
  subst d
  have hc : Nat.card m.ker = p := by
    have eq : (m.ker : Set S.Point) = {x | p • x = 0} := by
      ext x
      change m x = 0 ↔ p • x = 0
      rw [hm]
    change Nat.card ↥(m.ker : Set S.Point) = p
    rw [eq]
    exact ordinary
  letI := f.toRingHom.toAlgebra
  exact trace_sep_degree_contra p (M := S.FunctionField) (U := S.FunctionField)
    (hdeg f ev) (fun hs => (fiber A m f ev hs).trans hc)

end Q484.Crystal
