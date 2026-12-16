import Q484.Crystal.TraceV
import Q484.Crystal.TraceTwistTower

namespace Q484.Crystal
open WeierstrassCurve
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- The geometric multiplication inputs, expressed in terms of point kernels
and the field extension defined by the same map. -/
def TraceMultiplication (S : Affine L) [S.IsElliptic] : Prop :=
  ∀ [DecidableEq S.FunctionField] (A : TraceAtlas S) (d : ℕ), 0 < d →
  ∀ (m : S.Point →+ S.Point), (∀ P, m P = d • P) →
    (¬ p ∣ d → Nat.card m.ker = d*d) ∧
    ∀ (f : S.FunctionField →ₐ[L] S.FunctionField), tracePullEval A m f →
    letI := f.toRingHom.toAlgebra
    letI := Algebra.toModule (R := S.FunctionField) (A := S.FunctionField)
    Module.finrank S.FunctionField S.FunctionField = d^2 ∧
      (d = p → ¬ Algebra.IsSeparable S.FunctionField S.FunctionField)

set_option maxHeartbeats 1200000 in
theorem trace_v_step (S : Affine L) [S.IsElliptic] [CharP S.FunctionField p]
    [CharP (S.map (frobeniusEquiv L p).toRingHom).FunctionField p]
    (ordinary : Nat.card {x : S.Point // p • x = 0} = p)
    (mult : TraceMultiplication p S) :
    TraceSep (S.map (frobeniusEquiv L p).toRingHom).toAffine S p := by
  classical
  obtain ⟨A⟩ := trace_atlas S
  obtain ⟨B⟩ := trace_atlas (S.map (frobeniusEquiv L p).toRingHom).toAffine
  let m : S.Point →+ S.Point :=
    { toFun := fun P => p • P
      map_zero' := smul_zero p
      map_add' := fun P Q => smul_add p P Q }
  have hm : ∀ P, m P = p • P := fun _ => rfl
  have deg := (mult A p (Fact.out : p.Prime).pos m hm).2
  obtain ⟨π,pull,hc,_,ev,hd⟩ := trace_v S p A B m hm ordinary
    (fun f h => ⟨(deg f h).1,(deg f h).2 rfl⟩)
  have h := trace_sep_of_eval B π pull ev hd
  rw [hc] at h
  exact h

theorem trace_field_char (S : Affine L) : CharP S.FunctionField p := by
  constructor
  intro n
  rw [← map_natCast (algebraMap L S.FunctionField) n]
  rw [← CharP.cast_eq_zero_iff L p n]
  constructor
  · intro h
    exact (algebraMap L S.FunctionField).injective (h.trans (map_zero _).symm)
  · intro h
    rw [h,map_zero]

theorem trace_sep_source_eq {V W E : WeierstrassCurve L} [V.IsElliptic] [W.IsElliptic]
    [E.IsElliptic] {d : ℕ} (e : V = W) (h : TraceSep V.toAffine E.toAffine d) :
    TraceSep W.toAffine E.toAffine d := by
  subst W
  exact h

theorem trace_v_tower (E : WeierstrassCurve L) [E.IsElliptic]
    (ordinary : ∀ n, Nat.card {x : (inverseTwists p E n).toAffine.Point // p • x = 0} = p)
    (mult : ∀ n, TraceMultiplication p (inverseTwists p E n).toAffine)
    (n : ℕ) :
    TraceSep (inverseTwists p E n).toAffine (inverseTwists p E (n+1)).toAffine p := by
  letI : ∀ S : Affine L, CharP S.FunctionField p := trace_field_char p
  have h := trace_v_step p (inverseTwists p E (n+1)).toAffine (ordinary (n+1)) (mult (n+1))
  exact trace_sep_source_eq (inverseTwists_map p E n) h

end Q484.Crystal
