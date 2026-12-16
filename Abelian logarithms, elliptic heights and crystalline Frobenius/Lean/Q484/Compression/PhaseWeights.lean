import Q484.Compression.ExpSplit
import Q484.Compression.PhaseSupport
import Q484.Compression.SplitPhase

namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [DecidableEq σ]

private theorem filtered_degree (s : Finset σ) (d : σ →₀ ℕ) :
    (d.filter (· ∈ s)).degree ≤ d.degree := by
  have h : d.filter (· ∈ s) + d.filter (· ∉ s) = d := by
    ext x
    by_cases hx : x ∈ s <;> simp [Finsupp.filter_apply, hx]
  have hh := congrArg Finsupp.degree h
  rw [map_add] at hh
  omega

private theorem single_exp_weight (i : σ) (a : ℂ) (K n : ℕ) (hn : n < K) :
    (phaseCoupling K expWeight (C a * X i)).coeff (Finsupp.single i n) =
      a ^ n / (n.factorial : ℂ) := by
  rw [phaseCoupling, coeff_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul, X_pow_eq_monomial,
      coeff_monomial, if_pos rfl, mul_one, expWeight, div_eq_mul_inv, mul_comm]
  · intro k _ h
    have hne : Finsupp.single i k ≠ Finsupp.single i n := fun e =>
      h (by simpa using DFunLike.congr_fun e i)
    rw [coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul, X_pow_eq_monomial]
    simp [coeff_monomial, hne, Ne.symm hne]

theorem phaseWeights_coeff (full : Finset σ) (a : σ → ℂ) (K : ℕ)
    (d : σ →₀ ℕ) (hd : d.degree < K) :
    (phaseCoupling K expWeight (∑ i ∈ full, C (a i) * X i)).coeff
      (d.filter (· ∈ full)) =
        ∏ x : ↥full, (a x.val) ^ (d x.val) / ((d x.val).factorial : ℂ) := by
  have hprod : (∏ x : ↥full, (a x.val) ^ (d x.val) / ((d x.val).factorial : ℂ)) =
      ∏ x ∈ full, (a x) ^ (d x) / ((d x).factorial : ℂ) := by
    refine Finset.prod_bij (fun x _ => x.val) (fun x _ => x.property)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩
  rw [hprod]
  clear hprod
  induction full using Finset.induction_on with
  | empty =>
    have h : d.filter (· ∈ (∅ : Finset σ)) = 0 := by ext; simp [Finsupp.filter_apply]
    rw [h, Finset.sum_empty, Finset.prod_empty, phaseCoupling, coeff_sum,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [expWeight]
    · intro k _ hk
      simp [zero_pow hk]
  | @insert i s hi ih =>
    let e := d.filter (· ∈ insert i s)
    have he : e.degree < K := (filtered_degree _ _).trans_lt hd
    have h1 : e.filter (· ∈ ({i} : Finset σ)) = Finsupp.single i (d i) := by
      ext x
      by_cases hx : x = i
      · subst x; simp [e, Finsupp.filter_apply]
      · simp [Finsupp.filter_apply, hx, Finsupp.single_eq_of_ne hx]
    have h2 : e.filter (· ∉ ({i} : Finset σ)) = d.filter (· ∈ s) := by
      ext x
      by_cases hx : x = i
      · subst x; simp [Finsupp.filter_apply, hi]
      · simp [e, Finsupp.filter_apply, hx]
    have hn := (filtered_degree {i} e).trans_lt he
    rw [h1, Finsupp.degree_single] at hn
    have hp := phaseCoupling_linear_support {i} a K expWeight
    rw [Finset.sum_singleton] at hp
    have hz := phaseLinear_zero {i} a
    rw [Finset.sum_singleton] at hz
    have hq : ∀ b ∈ (phaseCoupling K expWeight (∑ j ∈ s, C (a j) * X j)).support,
        ∀ x ∈ ({i} : Finset σ), b x = 0 := by
      intro b hb x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact phaseCoupling_linear_support s a K expWeight b hb _ hi
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      phaseCoupling_exp_add_coeff K _ _ hz
        (phaseLinear_zero s a) e he, split_mul_coeff {i} _ _ hp hq e,
      h1, h2, ih, single_exp_weight i _ _ _ hn]

end Q484.Compression
