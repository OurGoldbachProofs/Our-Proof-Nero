import Q484.Crystal.TraceFrobScalar
import Q484.Crystal.TraceOrdinaryTower
import Q484.Crystal.TraceOrdinaryTransport

namespace Q484.Crystal
open WeierstrassCurve
variable {L O : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Ring O] [Module.Free ℤ O] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

def TraceFiberLaw (S E : Affine L) [S.IsElliptic] [E.IsElliptic] : Prop :=
  ∀ [DecidableEq S.FunctionField] (B : TraceAtlas S)
    (δ : S.Point →+ E.Point) (ψ : E.FunctionField →ₐ[L] S.FunctionField),
    tracePullEval B δ ψ → (letI := ψ.toRingHom.toAlgebra;
      Algebra.IsSeparable E.FunctionField S.FunctionField →
      Field.finSepDegree E.FunctionField S.FunctionField = Nat.card δ.ker)

def TraceEndLaw (E : Affine L) [E.IsElliptic] (ρ : O →+* AddMonoid.End E.Point) : Prop :=
  Function.Injective ρ ∧
  ∀ [DecidableEq E.FunctionField] (A : TraceAtlas E),
    (∀ x, x ≠ 0 → Finite (ρ x).ker ∧
      ∃ f : E.FunctionField →ₐ[L] E.FunctionField, tracePullEval A (ρ x) f) ∧
    (∀ (y : E.Point →+ E.Point) (g : E.FunctionField →ₐ[L] E.FunctionField),
      tracePullEval A y g → ∃ z, ρ z = y)

set_option maxHeartbeats 1600000 in
theorem trace_v_scalar (S E : Affine L) [S.IsElliptic] [E.IsElliptic]
    (hE : S.map (frobeniusEquiv L p).toRingHom = E)
    (hs : Nat.card {x : S.Point // p • x = 0} = p)
    (he : Nat.card {x : E.Point // p • x = 0} = p)
    (mult : TraceMultiplication p S) (fiber : TraceFiberLaw S E)
    (noSep : ∀ d, 0 < d → ¬ TraceSep S E d)
    (ρ : O →+* AddMonoid.End E.Point) (law : TraceEndLaw E ρ)
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  classical
  subst E
  letI : ∀ T : Affine L, CharP T.FunctionField p := trace_field_char p
  obtain ⟨A⟩ := trace_atlas S
  obtain ⟨B⟩ := trace_atlas (S.map (frobeniusEquiv L p).toRingHom).toAffine
  let m : S.Point →+ S.Point :=
    { toFun := fun P => p • P
      map_zero' := smul_zero p
      map_add' := fun P Q => smul_add p P Q }
  have hm : ∀ P, m P = p • P := fun _ => rfl
  have deg := (mult A p (Fact.out : p.Prime).pos m hm).2
  obtain ⟨π,pull,hc,fv,ev,hd⟩ := trace_v S p A B m hm hs
    (fun f h => ⟨(deg f h).1,(deg f h).2 rfl⟩)
  haveI : Finite π.ker :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (Fact.out : p.Prime).ne_zero)
  exact trace_frob_scalar p S A B π pull hd ev fv (fiber A) noSep he ρ law.1
    (law.2 B).1 (law.2 B).2 x

theorem trace_geometric_scalar {k : Type*} [Field k] [CharP k p] [Algebra k L]
    (E : WeierstrassCurve L) [E.IsElliptic] (hj : Transcendental k E.j)
    (ordinary : Nat.card {x : E.toAffine.Point // p • x = 0} = p)
    (mult : ∀ n, TraceMultiplication p (inverseTwists p E n).toAffine)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {E.j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (fiber : TraceFiberLaw (inverseTwists p E 1).toAffine E.toAffine)
    (ρ : O →+* AddMonoid.End E.toAffine.Point) (law : TraceEndLaw E.toAffine ρ)
    (x : O) : ∃ m : ℤ, x = (m : O) :=
  trace_v_scalar p (inverseTwists p E 1).toAffine E.toAffine (inverseTwists_map p E 0)
    (trace_ordinary_transport p E ordinary 1) ordinary (mult 1) fiber
    (trace_ordinary_tower p E hj (trace_ordinary_transport p E ordinary) mult torsion)
    ρ law x

end Q484.Crystal
