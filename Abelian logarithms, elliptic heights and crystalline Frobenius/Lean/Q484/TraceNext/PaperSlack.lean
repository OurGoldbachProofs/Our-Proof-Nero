import Q484.Scales.Paper

namespace Q484.TraceNext
open Q484.Scales Filter
set_option maxHeartbeats 1200000

private theorem quarter_pow {x : ℝ} (h : x ≤ -2) : (2 : ℝ)^x ≤ 1/4 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h).trans ?_
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  norm_num

private theorem slack_bound {Q R z E x y z' : ℝ} (hr : 2 ≤ R)
    (hq : 4 ≤ Q) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hx : 0 ≤ x ∧ x ≤ 1/4) (hy : 0 ≤ y ∧ y ≤ 1/4) (hsmall : z' ≤ 1) :
    let δ := x+y
    let bound := (2:ℝ)^(Q*R^E)
    let noise := bound*δ+z'
    let tol := noise/2
    δ ≤ 1 ∧ (2:ℝ)^(Q*R^z) ≤ bound-noise ∧ z'/2 ≤ tol := by
  intro δ bound noise tol
  have hr0 : 0 < R := by linarith only [hr]
  have hr1 : 1 ≤ R := by linarith only [hr]
  have hδ : 0 ≤ δ ∧ δ ≤ 1/2 := ⟨add_nonneg hx.1 hy.1, by unfold δ; linarith only [hx.2,hy.2]⟩
  have hA : 4 ≤ Q*R^z := hq.trans (le_mul_of_one_le_right
    (by linarith only [hq]) (Real.one_le_rpow hr1 (by linarith only [hz])))
  have hgap : 2 + Q*R^z ≤ Q*R^E := by
    calc
      _ ≤ Q*R^(z+1) := by
        rw [Real.rpow_add hr0, Real.rpow_one, ← mul_assoc]
        linarith only [hA, mul_le_mul_of_nonneg_left hr (by linarith only [hA] : 0 ≤ Q*R^z)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hE,hz])) (by linarith only [hq])
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hgap
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_two] at hpow
  have hb : 0 ≤ bound := by unfold bound; positivity
  have h₁ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by linarith only [hA] : 0 ≤ Q*R^z)
  refine ⟨hδ.2.trans (by norm_num), ?_, ?_⟩
  · change (2:ℝ)^(Q*R^z) ≤ bound - (bound*δ + z')
    change (2:ℝ)^2 * (2:ℝ)^(Q*R^z) ≤ bound at hpow
    linarith only [hpow,h₁,hsmall,mul_le_mul_of_nonneg_left hδ.2 hb]
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hb hδ.1))
      (by norm_num)


theorem paperSlack {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop, ∀ target : Option ℝ,
      let m := M i
      let R := smoothR m
      let P := (m:ℝ)*(D i)^(2*a)
      let Q := target.elim (m:ℝ) (fun _ => P)
      let x := target.elim ((2:ℝ)^(-2*P))
        (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
      let y := (2:ℝ)^(-2*(m:ℝ)^3)
      let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
      let δ := x+y
      let bound := (2:ℝ)^(Q*R^E)
      let noise := bound*δ+z'
      let tol := noise/2
      δ ≤ 1 ∧ (2:ℝ)^(Q*R^z) ≤ bound-noise ∧ z'/2 ≤ tol := by
  filter_upwards [hm.eventually (eventually_ge_atTop 4),
    hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i hm4 hd1 hr2
  intro target
  have hm' : 4 ≤ (M i:ℝ) := by exact_mod_cast hm4
  have hp : 4 ≤ (M i:ℝ)*(D i)^(2*a) := hm'.trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd1 (by positivity)))
  have hy : 0 ≤ (2:ℝ)^(-2*(M i:ℝ)^3) ∧ (2:ℝ)^(-2*(M i:ℝ)^3) ≤ 1/4 := by
    have h3 := one_le_pow₀ (show 1 ≤ (M i:ℝ) by linarith only [hm']) (n := 3)
    exact ⟨by positivity, quarter_pow (by linarith only [h3])⟩
  have hr1 : 1 ≤ smoothR (M i) := le_trans (by norm_num) hr2
  have hp0 : 0 ≤ (M i:ℝ)*(D i)^(2*a) := by linarith only [hp]
  cases target with
  | none =>
    refine slack_bound (Q := (M i:ℝ)) (R := smoothR (M i))
      (x := (2:ℝ)^(-2*((M i:ℝ)*(D i)^(2*a))))
      (z' := (2:ℝ)^(-((M i:ℝ)*(D i)^(2*a))*smoothR (M i))) hr2 hm' hz hE
      ⟨by positivity, quarter_pow (by linarith only [hp])⟩ hy ?_
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0) (smoothR_pos _).le
  | some t =>
    have hh := Real.one_le_rpow hr1
      (show 0 ≤ max (E+3) t + 2 + 1 by linarith only [hz,hE,le_max_left (E+3) t])
    have ht := le_mul_of_one_le_right hp0 hh
    have hx := quarter_pow
      (show -((M i:ℝ)*(D i)^(2*a)*smoothR (M i)^(max (E+3) t + 2 + 1)) ≤ -2
        by linarith only [hp,ht])
    have hx' : 0 ≤ (2:ℝ)^(-((M i:ℝ)*(D i)^(2*a)*smoothR (M i)^(max (E+3) t + 2 + 1))) :=
      by positivity
    exact slack_bound hr2 hp hz hE (And.intro hx' hx) hy (hx.trans (by norm_num))

end Q484.TraceNext
