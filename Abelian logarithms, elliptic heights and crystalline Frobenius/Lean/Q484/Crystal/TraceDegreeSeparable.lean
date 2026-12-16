import Q484.Crystal.TraceSepFactor
import Q484.Crystal.FrobTwist

namespace Q484.Crystal
open WeierstrassCurve.Affine

private theorem trace_order_pow {L : Type*} [Field L] (z : LaurentSeries L) (n : ℕ) :
    (z^n).order = (n : ℤ) * z.order := by
  by_cases hz : z = 0
  · subst z
    cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,HahnSeries.order_mul (pow_ne_zero _ hz) hz,ih,Nat.cast_succ]
    ring

set_option maxHeartbeats 1000000 in
theorem trace_degree_separable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [CharP V.FunctionField p] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ f)
    (degree : letI := f.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker) :
    letI := f.toRingHom.toAlgebra;
    Algebra.IsSeparable W.FunctionField V.FunctionField ∧
      Field.finSepDegree W.FunctionField V.FunctionField = Nat.card φ.ker := by
  have tr := trace_pull_translate A B φ f ev
  have pole := trace_origin_pole A B φ f tr ev
  have ord := trace_unramified_degree A B φ f degree tr pole
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower L W.FunctionField V.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  haveI : Module.Finite W.FunctionField V.FunctionField :=
    FiniteDimensional.of_finrank_pos (degree.symm ▸ Nat.card_pos)
  haveI : Algebra.IsSeparable W.FunctionField V.FunctionField := by
    by_contra h
    obtain ⟨g,hg,_⟩ := frob_weierstrass_twist (M := W.FunctionField) V p h
    let z := -traceGenericX W / traceGenericY W
    have e := congrArg (A.F 0) (hg z)
    change A.F 0 (_ ^ p) = A.F 0 (f z) at e
    have o : (A.F 0 (f z)).order = 1 := by
      unfold z
      simp only [map_div₀,map_neg]
      exact ord
    rw [map_pow] at e
    rw [← e,trace_order_pow] at o
    have hd : (p : ℤ) ∣ 1 := ⟨_,o.symm⟩
    have bad : p ∣ 1 := by exact_mod_cast hd
    exact (Fact.out : p.Prime).not_dvd_one bad
  exact ⟨inferInstance, by rw [Field.finSepDegree_eq_finrank_of_isSeparable]; exact degree⟩

end Q484.Crystal
