import Q484.Mixed.SeriesProduct
import Q484.AddChange.LayerIdeal
import Q484.Readout.JetClears

namespace Q484.Mixed

variable {α V F L : Type*} [Field F] [NormedField L] [IsUltrametricDist L]

private theorem weight_sum {ι : Type*} (s : Finset ι) (f : ι → L) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- The exponents in each convolution term add to h, independently of
the number of series and the number of monomials. -/
theorem seriesProduct_weight (S : Finset α) (P : α → ℕ → MvPolynomial V F)
    (φ : F →+* L) (C : α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ i ∈ S, ∀ j d, ‖φ ((P i j).coeff d)‖ ≤ C i * D ^ j)
    (h : ℕ) (d : V →₀ ℕ) :
    ‖φ ((seriesProduct S P h).coeff d)‖ ≤ (∏ i ∈ S, C i) * D ^ h := by
  classical
  induction S using Finset.induction_on generalizing h d with
  | empty =>
    rw [Finset.prod_empty, seriesProduct_empty]
    by_cases hh : h = 0
    · subst h
      by_cases hd : 0 = d <;> simp [MvPolynomial.coeff_one, hd]
    · simp [hh, pow_nonneg hD]
  | @insert i S hi ih =>
    have hC (j) (hj : j ∈ insert i S) : 0 ≤ C j := by
      simpa using (norm_nonneg _).trans (hb j hj 0 0)
    have hpos := hC i (Finset.mem_insert_self i S)
    have hprod : 0 ≤ ∏ j ∈ S, C j :=
      Finset.prod_nonneg fun j hj => hC j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, seriesProduct_insert S P hi, layerProduct,
      MvPolynomial.coeff_sum, map_sum]
    refine weight_sum _ _ ?_ ?_
    · positivity
    intro k hk
    have hsum : k + (h - k) = h :=
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [MvPolynomial.coeff_mul, map_sum]
    refine weight_sum _ _ ?_ ?_
    · positivity
    intro e _
    rw [map_mul, norm_mul]
    refine (mul_le_mul (hb i (Finset.mem_insert_self _ _) k e.1)
      (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)) (h - k) e.2)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, hsum]

open Q484.Smooth Q484.Readout NumberField

theorem seriesProduct_ideal {K X W : Type} [Field K] [NumberField K]
    (S : Finset X) (P : X → ℕ → MvPolynomial W K) (I J : Ideal (𝓞 K)) (A : ℕ)
    (hb : ∀ i ∈ S, ∀ j, j ≤ A → ∀ d,
      IdealClears (I * J ^ j * factorialIdeal j) ((P i j).coeff d))
    (h : ℕ) (hh : h ≤ A) (d : W →₀ ℕ) :
    IdealClears (I ^ S.card * J ^ h * factorialIdeal h)
      ((seriesProduct S P h).coeff d) := by
  classical
  induction S using Finset.induction_on generalizing h d with
  | empty =>
    rw [seriesProduct_empty]
    intro r _
    by_cases hz : h = 0
    · by_cases hd : 0 = d
      · subst d
        exact ⟨r, by simp [hz]⟩
      · exact ⟨0, by simp [hz, MvPolynomial.coeff_one, hd]⟩
    · exact ⟨0, by simp [hz]⟩
  | @insert i S hi ih =>
    rw [seriesProduct_insert S P hi, layerProduct, MvPolynomial.coeff_sum,
      Finset.card_insert_of_notMem hi]
    apply IdealClears.sum
    intro k hk
    have hkh : k ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [MvPolynomial.coeff_mul]
    apply IdealClears.sum
    intro e _
    refine ((hb i (Finset.mem_insert_self _ _) k (hkh.trans hh) e.1).mul
      (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)) (h-k)
        ((Nat.sub_le _ _).trans hh) e.2)).restrict ?_
    conv_lhs => rw [pow_succ I S.card, ← Nat.add_sub_of_le hkh, pow_add J]
    apply le_trans (Ideal.mul_mono le_rfl (factorialIdeal_add_le _ _))
    exact le_of_eq (by ac_rfl)

theorem seriesProduct_layerIdeal {K X : Type} [Field K] [NumberField K] {n : ℕ}
    (S : Finset X) (B : X → (Fin n → ℕ) → K) (I J : Ideal (𝓞 K))
    (A N : ℕ) (hN : 0 < N) (j : X → ℕ)
    (hb : ∀ i ∈ S, ∀ h, h ≤ A → ∀ k : Fin n → ℕ, (∑ l, k l) ≤ h →
      IdealClears (I * J ^ h * factorialIdeal h) (B i k))
    (h : ℕ) (hh : h ≤ A) (d : Fin n →₀ ℕ) :
    IdealClears (I ^ S.card * (J * Ideal.span {(N : 𝓞 K)}) ^ h * factorialIdeal h)
      ((seriesProduct S (fun i => layerPolynomial (B i) ((j i : K) / N)) h).coeff d) := by
  refine seriesProduct_ideal S _ I _ A ?_ h hh d
  intro i hi k hk e
  rw [mul_pow, ← mul_assoc, mul_right_comm _ _ (factorialIdeal k)]
  exact Q484.AddChange.layerIdeal (B i) _ k N hN (hb i hi k hk) (j i) k e le_rfl

end Q484.Mixed
