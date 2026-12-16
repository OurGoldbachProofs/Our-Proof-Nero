import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceMultiply
import Q484.Crystal.TraceRationalFinite

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V : WeierstrassCurve.Affine L} [V.IsElliptic]

theorem trace_rational_zero (V : WeierstrassCurve.Affine L) [V.IsElliptic] :
    TraceRationalMap (0 : AddMonoid.End V.Point) := by
  refine ⟨fun _ => 0, fun _ => 1, Eventually.of_forall fun p b => ?_⟩
  rw [map_one,map_zero,zero_div]
  exact ⟨one_ne_zero,rfl⟩

theorem trace_rational_one (V : WeierstrassCurve.Affine L) [V.IsElliptic] :
    TraceRationalMap (1 : AddMonoid.End V.Point) := by
  refine ⟨fun b => X b, fun _ => 1, Eventually.of_forall fun p b => ?_⟩
  rw [map_one,eval_X,div_one]
  exact ⟨one_ne_zero,rfl⟩

private theorem trace_rat_to_map [DecidableEq V.FunctionField] (A : TraceAtlas V)
    (φ : AddMonoid.End V.Point) (h : TraceRatPoint A φ) : TraceRationalMap φ := by
  rcases h with hz|⟨_,hx,hy⟩
  · refine ⟨fun _ => 0, fun _ => 1, ?_⟩
    filter_upwards [hz] with p hp
    intro b
    rw [map_one,map_zero,zero_div]
    exact ⟨one_ne_zero, (congrArg (fun D : V.Point => affineCoords V D b) hp).symm⟩
  have rat (b : Bool) : TraceRat A (fun p => affineCoords V (φ p) b) := by
    cases b
    · exact hx
    · exact hy
  choose z hz using fun b => show ∃ z : V.FunctionField, ∀ᶠ p in cofinite,
    (A.F p z).coeff 0 = affineCoords V (φ p) b from rat b
  choose P Q hPQ using fun b => trace_formula_fraction V (z b)
  refine ⟨P,Q,Filter.eventually_all.mpr fun b => ?_⟩
  filter_upwards [hz b,trace_formula_nonzero A (Q b) (hPQ b).1,
    trace_rational_formula A (P b) (Q b)] with p hp hn he
  exact ⟨hn,(he hn).symm.trans (by rw [← (hPQ b).2]; exact hp)⟩

variable [IsAlgClosed L] [Infinite L]

private theorem trace_map_to_rat [DecidableEq V.FunctionField] (A : TraceAtlas V)
    (φ : AddMonoid.End V.Point) (hφ : TraceRationalMap φ)
    (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P)) : TraceRatPoint A φ := by
  by_cases h : φ = 0
  · subst φ
    exact Or.inl (Eventually.of_forall fun _ => rfl)
  haveI : Finite φ.ker := trace_rational_finite φ hφ h two
  obtain ⟨f,hf⟩ := (trace_rational_map_iff A A φ).mp hφ
  unfold tracePullEval at hf
  exact Or.inr ⟨(trace_kernel_cofinite φ).eventually
    (show ∀ᶠ p : V.Point in cofinite, p ≠ 0 from eventually_cofinite.mpr (by simp)),
    ⟨f (traceGenericX V),hf.mono fun _ t => t.1⟩,
    ⟨f (traceGenericY V),hf.mono fun _ t => t.2⟩⟩

theorem trace_rational_add (φ ψ : AddMonoid.End V.Point)
    (hφ : TraceRationalMap φ) (hψ : TraceRationalMap ψ)
    (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P)) :
    TraceRationalMap (φ + ψ) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  exact trace_rat_to_map A (φ + ψ)
    ((trace_map_to_rat A φ hφ two).add (trace_map_to_rat A ψ hψ two))

theorem trace_rational_neg (φ : AddMonoid.End V.Point)
    (hφ : TraceRationalMap φ)
    (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P)) :
    TraceRationalMap (-φ) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  apply trace_rat_to_map A (-φ)
  change TraceRatPoint A (fun p => -(φ p))
  rcases trace_map_to_rat A φ hφ two with hz|⟨hn,hx,hy⟩
  · exact Or.inl (hz.mono fun _ hp => neg_eq_zero.mpr hp)
  refine Or.inr ⟨hn.mono fun _ hp => neg_ne_zero.mpr hp, hx.congr ?_, (hx.negY hy).congr ?_⟩
  · filter_upwards [hn] with p hp
    revert hp
    generalize φ p = D
    intro h
    cases D with
    | zero => exact (h rfl).elim
    | some => rfl
  · filter_upwards [hn] with p hp
    revert hp
    generalize φ p = D
    intro h
    cases D with
    | zero => exact (h rfl).elim
    | some => rfl

end Q484.Crystal

