import Q484.Signed.SigmaPointValue

namespace Q484.Signed
open PowerSeries
variable {F K : Type} [Field F] [NormedField K] [CompleteSpace K]
    (σ : F →+* K) (x y : K)

noncomputable def cmHRow (f : PowerSeries (PowerSeries F)) (n : ℕ) : PowerSeries K :=
  PowerSeries.C (y^n) * PowerSeries.map σ (coeff n f)

noncomputable def cmHTerm (f : PowerSeries (PowerSeries F)) (t : ℕ × ℕ) : K :=
  σ (coeff t.1 (coeff t.2 f)) * (x^t.1 * y^t.2)

private theorem cmHRow_value (f : PowerSeries (PowerSeries F))
    (hb : ∀ t, ‖cmHTerm σ x y f t‖ ≤ (1/2 : ℝ)^(t.1+t.2)) :
    ∃ a : ℕ → K, (∀ n, SeriesValue x (cmHRow σ y f n) (a n)) ∧
      Summable (fun n => ‖a n‖) ∧
      (∑' t, cmHTerm σ x y f t) = ∑' n, a n := by
  let g := fun t : ℕ × ℕ => cmHTerm σ x y f (t.2,t.1)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hn : Summable (fun t => ‖g t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity))
    intro t
    simpa only [g, pow_add, mul_comm] using hb (t.2,t.1)
  refine ⟨fun n => ∑' i, g (n,i), ?_, ?_, ?_⟩
  · intro n
    have he : (fun i => coeff i (cmHRow σ y f n) * x^i) = fun i => g (n,i) := by
      funext i
      simp only [cmHRow, coeff_C_mul, coeff_map, g, cmHTerm]
      ring
    unfold SeriesValue
    have hn' : Summable (fun i => ‖g (n,i)‖) := hn.comp_injective
      (show Function.Injective (fun i : ℕ => (n,i)) from fun _ _ h => (Prod.mk.inj h).2)
    constructor
    · rw [he]; exact hn'.of_norm.hasSum
    · have hh (i : ℕ) := congrFun he i
      simpa only [hh] using hn'
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hn.prod
    intro n
    exact norm_tsum_le_tsum_norm (hn.comp_injective
      (show Function.Injective (fun i : ℕ => (n,i)) from fun _ _ h => (Prod.mk.inj h).2))
  · exact ((Equiv.prodComm ℕ ℕ).tsum_eq (cmHTerm σ x y f)).symm.trans hn.of_norm.tsum_prod

private theorem cmHRow_mul (f g : PowerSeries (PowerSeries F)) (n : ℕ) :
    cmHRow σ y (f*g) n = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      cmHRow σ y f t.1 * cmHRow σ y g t.2 := by
  simp only [cmHRow, coeff_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have h : t.1 + t.2 = n := by simpa using ht
  rw [← h, pow_add, map_mul, map_mul]
  ring

theorem cmHSeries_value_mul (f g : PowerSeries (PowerSeries F))
    (hf : ∀ t, ‖cmHTerm σ x y f t‖ ≤ (1/2 : ℝ)^(t.1+t.2))
    (hg : ∀ t, ‖cmHTerm σ x y g t‖ ≤ (1/2 : ℝ)^(t.1+t.2))
    (he : f*g = 1) :
    (∑' t, cmHTerm σ x y f t) * (∑' t, cmHTerm σ x y g t) = 1 := by
  obtain ⟨a,ha,sa,ea⟩ := cmHRow_value σ x y f hf
  obtain ⟨b,hb,sb,eb⟩ := cmHRow_value σ x y g hg
  rw [ea, eb, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sa sb]
  have hv (n : ℕ) (s : Finset (ℕ × ℕ)) :
      SeriesValue x (∑ t ∈ s, cmHRow σ y f t.1 * cmHRow σ y g t.2)
        (∑ t ∈ s, a t.1 * b t.2) := by
    induction s using Finset.induction_on with
    | empty => simpa using SeriesValue.const x 0
    | @insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      exact ((ha t.1).mul (hb t.2)).add ih
  have hh (n : ℕ) : (∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, a t.1 * b t.2) =
      if n = 0 then 1 else 0 := by
    have h := hv n (Finset.HasAntidiagonal.antidiagonal n)
    rw [← cmHRow_mul, he] at h
    apply h.unique_of_eq (SeriesValue.const x _)
    by_cases hn : n = 0 <;> simp [cmHRow, coeff_one, hn]
  simp only [hh]
  exact (hasSum_ite_eq (0 : ℕ) (1 : K)).tsum_eq

end Q484.Signed


