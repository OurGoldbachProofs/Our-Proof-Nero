import Q484.Katz.ShortGeneral

namespace Q484.Katz

variable {K : Type*} [Field K] [CharZero K]

theorem shortModel_c6 (x y : K) : (shortModel x y).c₆ = 216 * y := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, shortModel]
  ring

theorem shortCurve_c6 (j : K) : (shortCurve j).c₆ = 216 * shortG₃ j :=
  shortModel_c6 (shortG₂ j) (shortG₃ j)

end Q484.Katz
