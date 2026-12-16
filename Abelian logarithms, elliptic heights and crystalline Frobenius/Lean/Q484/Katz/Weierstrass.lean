import Q484.Katz.Short

namespace Q484.Katz

variable {K : Type*} [Field K] [CharZero K] {j : K}

/-- Equation (7.5) in the coordinates X = x, Y = y/2. -/
def shortCurve (j : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -shortG₂ j / 4, -shortG₃ j / 4⟩

theorem shortCurve_delta (j : K) : (shortCurve j).Δ = shortDisc j := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortCurve, shortDisc]
  ring

theorem shortCurve_c4 (j : K) : (shortCurve j).c₄ = 12 * shortG₂ j := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, shortCurve]
  ring

theorem shortCurve_elliptic (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    (shortCurve j).IsElliptic := by
  constructor
  rw [shortCurve_delta, isUnit_iff_ne_zero]
  exact shortDisc_ne_zero h0 h1728

theorem shortCurve_j (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    letI := shortCurve_elliptic h0 h1728
    (shortCurve j).j = j := by
  let _ := shortCurve_elliptic h0 h1728
  change (shortCurve j).j = j
  rw [WeierstrassCurve.j_eq, shortCurve_delta, shortCurve_c4]
  apply Eq.trans _ (shortJ_eq h0 h1728)
  unfold shortJ
  rw [div_eq_mul_inv]
  ring

end Q484.Katz
