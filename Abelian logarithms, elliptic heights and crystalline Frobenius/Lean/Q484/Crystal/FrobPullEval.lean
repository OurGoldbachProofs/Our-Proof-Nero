import Q484.Crystal.FrobPullCoordinates
import Q484.Crystal.TraceFormulaCompose

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Filter
variable {k : Type*} [Field k] [DecidableEq k] (W : Affine k)

noncomputable def curvePointEquiv (e : k ≃+* k) :
    W.Point ≃+ (W.map e.toRingHom).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some _ _ ((W.map_nonsingular e.toRingHom.injective x y).mpr h)
  invFun
    | .zero => .zero
    | .some x y h => .some (e.symm x) (e.symm y)
        ((W.map_nonsingular e.toRingHom.injective _ _).mp (by simpa using h))
  left_inv := by
    rintro (_ | ⟨x,y,h⟩)
    · rfl
    · simp
  right_inv := by
    rintro (_ | ⟨x,y,h⟩)
    · rfl
    · simp
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨r,s,g⟩)
    any_goals rfl
    let i := e.toRingHom
    by_cases a : x = r ∧ y = W.negY r s
    · rw [Point.add_of_Y_eq a.1 a.2]
      exact (Point.add_of_Y_eq (congrArg i a.1) (by rw [a.2, map_negY])).symm
    · have en : ¬ (i x = i r ∧ i y = (W.map i).toAffine.negY (i r) (i s)) := by
        rw [map_negY]
        exact fun b => a ⟨i.injective b.1, i.injective b.2⟩
      rw [Point.add_some a]
      dsimp only
      rw [Point.add_some en, Point.some.injEq]
      simp only [i, map_slope, map_addX, map_addY, and_self]

private theorem frob_coeff_power (z : LaurentSeries k) (a : k)
    (h : traceExpansion z a) (n : ℕ) : (z^n).coeff 0 = a^n := by
  obtain ⟨w,rfl,rfl⟩ := h
  rw [← map_pow]
  change ((w^n : PowerSeries k) : LaurentSeries k).coeff 0 = _
  rw [PowerSeries.coeff_coe]
  simp

theorem relative_frob_pull_eval [W.IsElliptic] [DecidableEq W.FunctionField]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p]
    (A : TraceAtlas W) :
    tracePullEval A (curvePointEquiv W (frobeniusEquiv k p)).toAddMonoidHom
      (relativeFrobPull W p) := by
  unfold tracePullEval
  filter_upwards [show ∀ᶠ q : W.Point in cofinite, q ≠ 0 from
    eventually_cofinite.mpr (by simp)] with q hq
  cases q with
  | zero => exact (hq rfl).elim
  | some x y h =>
    rw [relative_frob_pull_X,relative_frob_pull_Y,map_pow,map_pow]
    obtain ⟨hx,hy⟩ := A.expansion x y h
    exact ⟨frob_coeff_power _ _ hx p, frob_coeff_power _ _ hy p⟩

end Q484.Crystal
