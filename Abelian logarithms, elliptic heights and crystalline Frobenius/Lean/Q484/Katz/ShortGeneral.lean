import Q484.Katz.Weierstrass

namespace Q484.Katz

variable {K : Type*} [Field K] [CharZero K] {x y : K}

def shortModel (x y : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -x / 4, -y / 4⟩

theorem shortModel_delta (x y : K) : (shortModel x y).Δ = x ^ 3 - 27 * y ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortModel]
  ring

theorem shortModel_c4 (x y : K) : (shortModel x y).c₄ = 12 * x := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, shortModel]
  ring

theorem shortModel_elliptic (h : x ^ 3 - 27 * y ^ 2 ≠ 0) :
    (shortModel x y).IsElliptic := by
  constructor
  rwa [shortModel_delta, isUnit_iff_ne_zero]

theorem shortModel_j (h : x ^ 3 - 27 * y ^ 2 ≠ 0) :
    letI := shortModel_elliptic h
    (shortModel x y).j = 1728 * x ^ 3 / (x ^ 3 - 27 * y ^ 2) := by
  let _ := shortModel_elliptic h
  change (shortModel x y).j = 1728 * x ^ 3 / (x ^ 3 - 27 * y ^ 2)
  rw [WeierstrassCurve.j_eq, shortModel_delta, shortModel_c4, div_eq_mul_inv]
  ring

theorem shortModel_eq_shortCurve (j : K) :
    shortModel (shortG₂ j) (shortG₃ j) = shortCurve j := rfl

theorem shortModel_zero_elliptic : (shortModel (0 : K) 1).IsElliptic :=
  shortModel_elliptic (by norm_num)

theorem shortModel_1728_elliptic : (shortModel (1 : K) 0).IsElliptic :=
  shortModel_elliptic (by norm_num)

theorem shortModel_j_zero :
    letI := shortModel_zero_elliptic (K := K)
    (shortModel (0 : K) 1).j = 0 := by
  simpa using shortModel_j (x := (0 : K)) (y := 1) (by norm_num)

theorem shortModel_j_1728 :
    letI := shortModel_1728_elliptic (K := K)
    (shortModel (1 : K) 0).j = 1728 := by
  simpa using shortModel_j (x := (1 : K)) (y := 0) (by norm_num)

end Q484.Katz
