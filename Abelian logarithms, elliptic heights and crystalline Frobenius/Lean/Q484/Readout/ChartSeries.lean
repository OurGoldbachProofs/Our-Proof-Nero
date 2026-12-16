import Q484.Readout.JetConvolution

namespace Q484.Readout
open MvPolynomial
noncomputable section

variable {F T ι : Type} [Field F] {d : ℕ}
  (σ : T → F →+* ℂ) (w : T → Fin d → ℂ)

def HasChartSeries (f : T → ℂ) : Prop :=
  ∃ a : (Fin d → ℕ) → F, ∀ t, HasSum (fun k => σ t (a k) * ∏ i, w t i ^ k i) (f t)

theorem chartSeries_one : HasChartSeries σ w (fun _ => 1) := by
  classical
  refine ⟨fun k => if k = 0 then 1 else 0, fun t => ?_⟩
  refine (hasSum_ite_eq (0 : Fin d → ℕ) (1 : ℂ)).congr_fun ?_
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  · simp [hk, Ne.symm hk]

theorem HasChartSeries.mul {f g : T → ℂ}
    (hf : HasChartSeries σ w f) (hg : HasChartSeries σ w g) :
    HasChartSeries σ w (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨jetConvolution a b, fun t => jetConvolution_hasSum (σ t) a b (w t) (ha t) (hb t)⟩

theorem chartSeries_monomial (z : T → ι → ℂ)
    (hz : ∀ i, HasChartSeries σ w (fun t => z t i)) (j : ι →₀ ℕ) :
    HasChartSeries σ w (fun t => ∏ i ∈ j.support, z t i ^ j i) := by
  classical
  have hp (i : ι) (n : ℕ) : HasChartSeries σ w (fun t => z t i ^ n) := by
    induction n with
    | zero => simpa using chartSeries_one σ w
    | succ n ih => simpa only [pow_succ] using HasChartSeries.mul σ w ih (hz i)
  generalize j.support = s
  induction s using Finset.induction_on with
  | empty => simpa using chartSeries_one σ w
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact HasChartSeries.mul σ w (hp i (j i)) ih

/-- All choices precede the polynomial and the evaluation index. In particular
the coefficients can be shared by distinct embeddings and radii. -/
theorem chartSeries_polynomial (z : T → ι → ℂ)
    (hz : ∀ i, HasChartSeries σ w (fun t => z t i)) :
    ∃ G : (ι →₀ ℕ) → (Fin d → ℕ) → F, ∀ (q : MvPolynomial ι F) (t : T),
      HasSum (fun k => σ t (∑ j ∈ q.support, q.coeff j * G j k) * ∏ i, w t i ^ k i)
        (eval (z t) (MvPolynomial.map (σ t) q)) := by
  classical
  have h := chartSeries_monomial σ w z hz
  unfold HasChartSeries at h
  choose G hG using h
  refine ⟨G, fun q t => ?_⟩
  have he : eval (z t) (MvPolynomial.map (σ t) q) =
      ∑ j ∈ q.support, σ t (q.coeff j) * ∏ i ∈ j.support, z t i ^ j i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    rfl
  rw [he]
  simpa only [map_sum, map_mul, Finset.sum_mul, mul_assoc] using
    hasSum_sum (s := q.support) (fun j _ => (hG j t).mul_left (σ t (q.coeff j)))

theorem chartSeries_radius (z : T → ι → ℂ) (r : T → ℂ)
    (hz : ∀ i, HasChartSeries σ (fun t j => r t * w t j) (fun t => z t i)) :
    ∃ G : (ι →₀ ℕ) → (Fin d → ℕ) → F, ∀ (q : MvPolynomial ι F) (t : T),
      HasSum (fun k => σ t (∑ j ∈ q.support, q.coeff j * G j k) *
          r t ^ (∑ i, k i) * ∏ i, w t i ^ k i)
        (eval (z t) (MvPolynomial.map (σ t) q)) := by
  obtain ⟨G, hG⟩ := chartSeries_polynomial σ (fun t j => r t * w t j) z hz
  refine ⟨G, fun q t => (hG q t).congr_fun ?_⟩
  intro k
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

end
end Q484.Readout
