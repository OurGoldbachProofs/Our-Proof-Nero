import Q484.Tensor.EnvelopeVal
import Q484.Local.CorrectedFiniteMatrix

namespace Q484.Local
open NumberField IsDedekindDomain

variable {F : Type*} [Field F] [NumberField F] {t c : ℕ}

theorem receiving_approx_finite (U : Matrix (Fin c) (Fin t) F)
    (bad : FinitePlace F → Finset (Fin t)) (M : FinitePlace F → ℝ) (B : ℕ)
    (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - U h j) ≤
      (l ((2 : F) ^ B))⁻¹ / M l)
    (l : FinitePlace F) (i : Fin c) (j : Fin t) :
    l (U i j) ≤ max (l ((t.factorial : F)^c))⁻¹ ((l ((2 : F)^B))⁻¹ / M l) := by
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  have hi : ∀ z : ℤ, l (z : F) ≤ 1 := by
    intro z
    exact hna.apply_intCast_le_one (by simp) (map_one l) (fun a => l.val.map_neg a)
  let a := rowLagrange (rowNode F) (bad l) c i j
  have h := hna a (-(a - U i j))
  rw [show l (-(a - U i j)) = l (a - U i j) from l.val.map_neg _, ← sub_eq_add_neg, sub_sub_cancel] at h
  exact h.trans (max_le_max (rowLagrange_finite_bound (bad l) c (hc l) i j l.val hi)
    (hv l i j))

section
variable {K : Type*} [Field K] [NumberField K]
private theorem reverse_receiving_ball {F : Type*} [NormedField F] [Algebra K F]
    (q : HeightOneSpectrum (𝓞 K))
    (compatible : ∀ x : K, ‖algebraMap K F x‖ ≤ 1 → q.valuation K x ≤ 1)
    (x : K) (hx : q.valuation K x ≤ 1) : ‖algebraMap K F x‖ ≤ 1 := by
  by_contra! h
  obtain ⟨a, ha⟩ := q.valuation_exists_uniformizer K
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖algebraMap K F a⁻¹‖ h
  have hunit : ‖algebraMap K F (a⁻¹ / x ^ n)‖ ≤ 1 := by
    rw [map_div₀, map_pow, norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans h) n),
      one_mul]
    exact hn.le
  have hq := compatible _ hunit
  have hx0 : x ≠ 0 := by
    intro he
    norm_num [he] at h
  have hpos : 0 < q.valuation K (x ^ n) :=
    (q.valuation K).pos_iff.mpr (pow_ne_zero _ hx0)
  rw [map_div₀, div_le_iff₀ hpos, one_mul, map_inv₀, ha, map_pow] at hq
  have hbad := hq.trans (pow_le_one₀ (show 0 ≤ q.valuation K x from zero_le) hx)
  rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hbad
  norm_num at hbad

end
theorem receiving_approx_bound {W : Type*} (K : W → Type*) [∀ w, NormedField (K w)]
    [∀ w, Algebra F (K w)] (prime : W → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ w (a : F), ‖algebraMap F (K w) a‖ ≤ 1 → (prime w).valuation F a ≤ 1)
    (U : Matrix (Fin c) (Fin t) F) (bad : FinitePlace F → Finset (Fin t))
    (M : FinitePlace F → ℝ) (B : ℕ) (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - U h j) ≤
      (l ((2 : F) ^ B))⁻¹ / M l)
    (R : ℝ) (hm : ∀ l, 1 ≤ M l)
    (hd : ∀ w, ‖algebraMap F (K w) ((t.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R) :
    ∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ R := by
  intro w i j
  let d := (t.factorial : F)^c * (2 : F)^B
  have hd0 : d ≠ 0 := by
    have ht : (t.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
    exact mul_ne_zero (pow_ne_zero _ ht) (by norm_num)
  have hinv (a : ℝ) (ha : 0 ≤ a) : a * a⁻¹ ≤ 1 := by
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · exact (mul_inv_cancel₀ h.ne').le
  have clear (l : FinitePlace F) : l (d * U i j) ≤ Real.exp 0 := by
    have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
    have hn (n : ℕ) : l (n : F) ≤ 1 :=
      hna.apply_natCast_le_one (by simp) (map_one l)
    have ha : l ((t.factorial : F)^c) ≤ 1 := by simpa using hn (t.factorial^c)
    have hb : l ((2 : F)^B) ≤ 1 := by simpa using hn (2^B)
    rw [Real.exp_zero, map_mul]
    refine (mul_le_mul_of_nonneg_left (receiving_approx_finite U bad M B hc hv l i j)
      (NonnegHomClass.apply_nonneg l _)).trans ?_
    unfold d
    rw [map_mul, mul_max_of_nonneg _ _ (mul_nonneg (NonnegHomClass.apply_nonneg l _)
      (NonnegHomClass.apply_nonneg l _))]
    apply max_le
    · rw [mul_right_comm]
      exact (mul_le_mul (hinv _ (NonnegHomClass.apply_nonneg l _)) hb
        (NonnegHomClass.apply_nonneg l _) zero_le_one).trans (one_mul 1).le
    · refine (mul_le_mul_of_nonneg_left (div_le_self (inv_nonneg.mpr
        (NonnegHomClass.apply_nonneg l _)) (hm l)) (by positivity)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul ha (hinv _ (NonnegHomClass.apply_nonneg l _))
        (by positivity) zero_le_one).trans (one_mul 1).le
  have hv' : (prime w).valuation F (d * U i j) ≤ 1 := by
    simpa using Q484.Tensor.envelopeVal_le (prime w) (d * U i j) (fun _ => 0) clear
  have he := reverse_receiving_ball (F := K w) (prime w) (compatible w) _ hv'
  rw [map_mul, norm_mul] at he
  refine le_trans ?_ (hd w)
  have hne : algebraMap F (K w) d ≠ 0 := fun h => hd0
    ((algebraMap F (K w)).injective (h.trans (map_zero _).symm))
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hne), mul_comm]
  exact he

end Q484.Local

