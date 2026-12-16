import Q484.Readout.ChartSeries
import Q484.Readout.JetClears

namespace Q484.Readout
open MvPolynomial
open scoped NumberField

variable {F T ι : Type} [Field F] [NumberField F] {d : ℕ}
  (σ : T → F →+* ℂ) (w : T → Fin d → ℂ) (I J : Ideal (𝓞 F)) (B : ℕ)

def IntegralSeries (n : ℕ) (f : T → ℂ) : Prop :=
  ∃ a : (Fin d → ℕ) → F, JetClears I J n B a ∧
    ∀ t, HasSum (fun k => σ t (a k) * ∏ i, w t i ^ k i) (f t)

theorem integralSeries_one : IntegralSeries σ w I J B 0 (fun _ => 1) := by
  refine ⟨_, JetClears.one I J B, fun t => ?_⟩
  refine (hasSum_ite_eq (0 : Fin d → ℕ) (1 : ℂ)).congr_fun ?_
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  · simp [hk, Ne.symm hk]

theorem integralSeries_mul {n m : ℕ} {f g : T → ℂ}
    (hf : IntegralSeries σ w I J B n f) (hg : IntegralSeries σ w I J B m g) :
    IntegralSeries σ w I J B (n + m) (fun t => f t * g t) := by
  obtain ⟨a,da,ha⟩ := hf
  obtain ⟨b,db,hb⟩ := hg
  exact ⟨_, da.mul db, fun t => jetConvolution_hasSum (σ t) a b (w t) (ha t) (hb t)⟩

theorem integralSeries_monomial (z : T → ι → ℂ)
    (hz : ∀ i, IntegralSeries σ w I J B 1 (fun t => z t i)) (j : ι →₀ ℕ) :
    IntegralSeries σ w I J B (∑ i ∈ j.support, j i)
      (fun t => ∏ i ∈ j.support, z t i ^ j i) := by
  classical
  have hp (i : ι) (n : ℕ) : IntegralSeries σ w I J B n (fun t => z t i ^ n) := by
    induction n with
    | zero => simpa using integralSeries_one σ w I J B
    | succ n ih => simpa only [pow_succ] using integralSeries_mul σ w I J B ih (hz i)
  generalize j.support = s
  induction s using Finset.induction_on with
  | empty => simpa using integralSeries_one σ w I J B
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact integralSeries_mul σ w I J B (hp i (j i)) ih

theorem integralSeries_radius (z : T → ι → ℂ) (r : T → ℂ)
    (hz : ∀ i, IntegralSeries σ (fun t j => r t * w t j) I J B 1 (fun t => z t i)) :
    ∃ G : (ι →₀ ℕ) → (Fin d → ℕ) → F,
      (∀ j, JetClears I J (∑ i ∈ j.support, j i) B (G j)) ∧
      (∀ j t, HasSum (fun k => σ t (G j k) * r t ^ (∑ i, k i) * ∏ i, w t i ^ k i)
        (∏ i ∈ j.support, z t i ^ j i)) ∧
      ∀ (q : MvPolynomial ι F) (t : T),
      HasSum (fun k => σ t (∑ j ∈ q.support, q.coeff j * G j k) *
          r t ^ (∑ i, k i) * ∏ i, w t i ^ k i)
        (eval (z t) (MvPolynomial.map (σ t) q)) := by
  classical
  have h := integralSeries_monomial σ (fun t j => r t * w t j) I J B z hz
  unfold IntegralSeries at h
  choose G hd hs using h
  have hg (j : ι →₀ ℕ) (t : T) :
      HasSum (fun k => σ t (G j k) * r t ^ (∑ i, k i) * ∏ i, w t i ^ k i)
        (∏ i ∈ j.support, z t i ^ j i) := by
    refine (hs j t).congr_fun ?_
    intro k
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  refine ⟨G,hd,hg,fun q t => ?_⟩
  have he : eval (z t) (MvPolynomial.map (σ t) q) =
      ∑ j ∈ q.support, σ t (q.coeff j) * ∏ i ∈ j.support, z t i ^ j i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    rfl
  rw [he]
  simpa only [map_sum, map_mul, Finset.sum_mul, mul_assoc] using
    hasSum_sum (s := q.support) (fun j _ => (hg j t).mul_left (σ t (q.coeff j)))

end Q484.Readout
