import Q484.Signed.SigmaKahlerDisc

namespace Q484.Signed
universe u

theorem sigma_explicit_coefficients {K H : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] {ω η xf : H} {l n d : K} (hl : l ≠ 0)
    (h : d • ω = (-2*l^2) • xf + (2*n) • η) :
    l • xf = (n/l) • η + (-(d/(2*l))) • ω := by
  have hn : 2*l ≠ 0 := mul_ne_zero (by norm_num) hl
  suffices he : (2*l) • (l • xf - ((n/l) • η + (-(d/(2*l))) • ω)) = 0 from
    sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hn)
  rw [smul_sub, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
    show 2*l*(n/l) = 2*n by field_simp,
    show 2*l* -(d/(2*l)) = -d by field_simp,
    neg_smul, h]
  module

theorem sigma_explicit_pull {K : Type*} [Field K] [CharZero K]
    {A U : Type u} [Field A] [Field U] [Algebra K A] [Algebra K U]
    [Algebra A U] [IsScalarTower K A U]
    {ω : KaehlerDifferential K U} {ω' : KaehlerDifferential K A}
    {x : U} {x' : A} {l n d : K} (hl : l ≠ 0)
    (hω : KaehlerDifferential.map K K A U ω' = l • ω)
    (h : d • sigmaDifferentialClass ω 1 =
      (-2*l^2) • sigmaDifferentialClass ω (algebraMap A U x') + (2*n) • sigmaDifferentialClass ω x) :
    Q484.Crystal.formsRestrict K A U (sigmaDifferentialClass ω' x') =
      (n/l) • sigmaDifferentialClass ω x + (-(d/(2*l))) • sigmaDifferentialClass ω 1 := by
  rw [sigmaDifferentialClass_pull hω]
  exact sigma_explicit_coefficients hl h

end Q484.Signed
