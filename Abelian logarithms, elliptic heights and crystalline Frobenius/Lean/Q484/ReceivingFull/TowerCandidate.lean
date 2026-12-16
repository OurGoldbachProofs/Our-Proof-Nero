import Q484.ReceivingFull.Candidate
import Q484.ReceivingFull.TowerCandidateBounds
import Q484.PositiveSection.LetterJetPower
import Q484.Scales.Absorption

namespace Q484.ReceivingFull
open Real Filter Q484.Scales Q484.PositiveSection Q484.Local Q484.Smooth MvPolynomial

set_option maxHeartbeats 2000000 in
/-- The polynomial data of physical_polynomial_bits, uniformly in the
coefficient field and the finite alphabet chosen at each index. -/
theorem tower_candidate {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a)
    {V : Type} [Fintype V] (k d₀ d w e : ℕ) (hd₀ : k+75 ≤ d₀)
    (A radius δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let M := ⌈precision 0 (m i) (D i) * R^((d₀+1 : ℕ) : ℝ)⌉₊
    let J := m i * ⌈R⌉₊^(k+65)
    let P := precision a (m i) (D i)
    let deg := d*(M+1)
    let bits := deg*(Fintype.card V + w*⌈Real.logb 2 R⌉₊)+1+M/2+1
    ∀ r : ℝ, r ≤ (m i : ℝ)*R^e →
    let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1 (Real.exp (A*M)*Real.exp r+2))
    (bits : ℝ) ≤ P ∧ (J : ℝ) ≤ P ∧ (deg : ℝ) ≤ P ∧ Hq ≤ P ∧
    ∀ {K F U : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
      (q : U → MvPolynomial V F), (∀ u, (q u).totalDegree ≤ deg) →
      (∀ (ψ : F →+* ℂ) u b, ‖ψ ((q u).coeff b)‖ ≤ Real.exp Hq) →
      (discCutoff bits deg J radius δ (2*P) : ℝ) ≤ P*R^d₀ ∧
      (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
      ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤
        (2 : ℝ)^(P*R^d₀) := by
  let C := d₀ + 2 + e
  have top := smooth_top.comp scale.m_top
  have large (z : ℝ) : ∀ᶠ i in atTop, z ≤ smoothR (m i) :=
    top.eventually (eventually_ge_atTop z)
  have jet := scale.m_top.eventually (letterJetPower (k+65) C (by unfold C; omega))
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1), jet,
    scale.absorb 0 100 0 ((C+2 : ℕ) : ℝ) (show 0 < 2*a by positivity),
    large 100, large d, large (Fintype.card V),
    large ((d : ℝ)*(Fintype.card V + 3*w)+3), large A, large (Real.log (max 1 radius)),
    large (Real.log (1/δ))] with i hm hj hpow hR hd hv hw hA' hu hl
  intro R M J P deg bits r hr Hq
  let S := (m i : ℝ)*R^C
  change 100 ≤ R at hR
  have hR₁ : 1 ≤ R := by linarith
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hR₁)
  have hM : (M : ℝ) ≤ S := by
    have he : M = ⌈(m i : ℝ) * R^(d₀+1)⌉₊ := by
      simp only [M, precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_natCast]
    rw [he]
    exact letterCeil hm (by linarith : 2 ≤ R) (d₀+1) C (by unfold C; omega)
  have hr' : r ≤ S := hr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR₁ (show e ≤ C by unfold C; omega)) (Nat.cast_nonneg _))
  have hP : 100*(S*R^2) ≤ P := by
    simp only [Real.rpow_zero, mul_one, Real.rpow_natCast] at hpow
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (m i)))
    change 100 * ((m i : ℝ)*R^C*R^2) ≤ (m i : ℝ)*(100*R^(C+2))
    rw [pow_add]
    exact le_of_eq (by ring)
  obtain ⟨hb,hj',hd',hh,hcut,hmass⟩ := tower_candidate_bounds d (Fintype.card V) w M J
    A radius δ r R S P hA hδ hd1 hr' hR hS hM hj hd hv hw hA' hu hl hP
  refine ⟨hb,hj',hd',hh,?_⟩
  intro K F U _ _ _ _ q hq hpA
  have hp : 1 ≤ P := by
    have h := one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ hR₁ (n := 2))
    linarith only [h, hP]
  have hRpow : 100 ≤ R^d₀ := hR.trans (by
    simpa using pow_le_pow_right₀ hR₁ (show 1 ≤ d₀ by omega))
  have hbig := mul_le_mul_of_nonneg_left hRpow (zero_le_one.trans hp)
  have hbudget : P ≤ P*R^d₀ := by linarith only [hbig,hp]
  exact candidate_bounds (K := K) q bits deg J radius δ P Hq (P*R^d₀) hq hpA hcut
    (by linarith only [hp, hbig]) (hd'.trans hbudget)
    (hmass.trans (mul_le_mul_of_nonneg_right hbudget (Real.log_nonneg (by norm_num))))

end Q484.ReceivingFull
