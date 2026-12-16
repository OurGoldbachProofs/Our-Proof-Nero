import Q484.Signed.SigmaPointUnique

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    {E : WeierstrassCurve K} {v : PowerSeries K}

private theorem cm_odd_values {u : PowerSeries K} {x a b : K}
    (odd : ∀ n : ℕ, Even n → coeff n u = 0)
    (ha : SeriesValue x u a) (hb : SeriesValue (-x) u b) : b = -a := by
  have he : (fun n : ℕ => coeff n u * (-x)^n) = (fun n : ℕ => -(coeff n u * x^n)) := by
    funext n
    rcases Nat.even_or_odd n with h | h
    · simp [odd n h]
    · rw [h.neg_pow,mul_neg]
  have hs := hb.1
  rw [he] at hs
  exact hs.unique ha.1.neg

theorem cm_chart_neg (d : SigmaFormalChart E v) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {x : K} {P Q : E.toAffine.Point} (hp : d.atPoint x P) (hq : d.atPoint (-x) Q) :
    Q = -P := by
  classical
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨⟨u,hu,he,_⟩,hw⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w
    (by rw [d.tangent]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  have ht (n : ℕ) (hn : Even n) : coeff n d.t = 0 := by
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff,d.zero_t]
    | succ n =>
      rw [hu,coeff_succ_X_mul]
      apply he
      rw [Nat.even_iff] at hn
      rw [Nat.odd_iff]
      omega
  obtain ⟨a,b,ha,hb,_,hp',rfl⟩ := hp
  obtain ⟨c,e,hc,he',_,hq',rfl⟩ := hq
  have hca := cm_odd_values ht ha hc
  have heb := cm_odd_values hw hb he'
  rw [Point.neg_some,Point.some.injEq]
  simp [hca,heb,negY,h1,h3,div_neg,neg_div]

theorem cm_sum_nonzero [DecidableEq K] (d : SigmaFormalChart E v) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {ι : Type*} (P : ι → E.toAffine.Point) (q : ι → K)
    (n : ℕ) (hn : 0 < n)
    (pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ i, d.atPoint ((m : K)*q i) (m • P i))
    (i j : ι) (hfree : ∀ m : ℕ, 0 < m → m • (P i + P j) ≠ 0) : q i + q j ≠ 0 := by
  intro h
  have hj := pts n hn (dvd_refl n) j
  have eq : q j = -q i := by linear_combination h
  rw [eq,mul_neg] at hj
  apply hfree n hn
  rw [smul_add,cm_chart_neg d h1 h3 (pts n hn (dvd_refl n) i) hj,add_neg_cancel]

end Q484.Signed
