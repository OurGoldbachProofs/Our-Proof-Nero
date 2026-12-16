import Q484.Division.IdealCost

namespace Q484.Division
open NumberField IsDedekindDomain
variable {F : Type*} [Field F] [NumberField F]

private theorem idealBall_compare (q : HeightOneSpectrum (𝓞 F)) (x y : F)
    (h : FinitePlace.mk q x ≤ FinitePlace.mk q y) :
    q.valuation F x ≤ q.valuation F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal q)).le_iff_le.mp
    (NNReal.coe_le_coe.mp h)

private theorem idealBall_rep (q : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    ∃ z : F, z ≠ 0 ∧ q.valuation F z = WithZero.exp (-(m : ℤ)) ∧
      Real.log (FinitePlace.mk q z) = -((m : ℝ) * Real.log (Ideal.absNorm q.asIdeal : ℝ)) := by
  obtain ⟨z, hz⟩ := q.valuation_surjective F (WithZero.exp (-(m : ℤ)))
  have hne : q.valuation F z ≠ 0 := ne_of_eq_of_ne hz WithZero.coe_ne_zero
  refine ⟨z, (q.valuation F).ne_zero_iff.mp hne, hz, ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hne]
  push_cast
  rw [Real.log_zpow, hz, WithZero.log_exp]
  simp

/-- A coset of a nonzero integral ideal is cut out by finite balls with exact
logarithmic cost. Extra places for the centre have unit radius. -/
theorem idealBalls (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (b : F) :
    ∃ (s : Finset (FinitePlace F)) (r : FinitePlace F → ℝ),
      (∀ v ∈ s, ∃ z : F, z ≠ 0 ∧ v z = r v) ∧
      (∑ v ∈ s, Real.log (r v)) = -Real.log (Ideal.absNorm J : ℝ) ∧
      ∀ x : F, (∀ v ∉ s, v x ≤ 1) → (∀ v ∈ s, v (x-b) ≤ r v) →
        x-b ∈ (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  classical
  obtain ⟨t, n, ht, hc⟩ := ideal_cost_exists J hJ
  obtain ⟨u, hu⟩ : ∃ u : Finset (FinitePlace F), ∀ v ∉ u, v b ≤ 1 := by
    by_cases hb : b = 0
    · exact ⟨∅, fun v _ => by simp [hb]⟩
    have hf := FinitePlace.hasFiniteMulSupport hb
    refine ⟨hf.toFinset, fun v hv => le_of_eq ?_⟩
    by_contra hn
    exact hv (hf.mem_toFinset.mpr hn)
  let m := fun q => if q ∈ t then n q else 0
  choose z hn hz hlog using fun q => idealBall_rep q (m q)
  let r := fun v : FinitePlace F => v (z v.maximalIdeal)
  let s := t.image FinitePlace.mk ∪ u
  have hr (q : HeightOneSpectrum (𝓞 F)) : r (FinitePlace.mk q) = FinitePlace.mk q (z q) := by
    simp only [r, FinitePlace.maximalIdeal_mk]
  refine ⟨s, r, fun v _ => ⟨_, hn v.maximalIdeal, rfl⟩, ?_, ?_⟩
  · rw [← Finset.sum_subset (show t.image FinitePlace.mk ⊆ s from Finset.subset_union_left) ?_]
    · rw [Finset.sum_image (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h), ← hc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q hq => by rw [hr, hlog]; simp [m, hq]
    · intro v _ hv
      have hq : v.maximalIdeal ∉ t := fun h =>
        hv (Finset.mem_image.mpr ⟨_, h, FinitePlace.mk_maximalIdeal v⟩)
      have he := hlog v.maximalIdeal
      rw [FinitePlace.mk_maximalIdeal] at he
      simpa only [m, ite_eq_right hq, Nat.cast_zero, zero_mul, neg_zero] using he
  intro x hx hy
  have hval (q : HeightOneSpectrum (𝓞 F)) :
      q.valuation F (x-b) ≤ WithZero.exp (-(m q : ℤ)) := by
    by_cases hv : FinitePlace.mk q ∈ s
    · rw [← hz]
      exact idealBall_compare q _ _ ((hy _ hv).trans_eq (hr q))
    have hq : q ∉ t := fun h => hv (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    have hb := hu (FinitePlace.mk q) (fun h => hv (Finset.mem_union_right _ h))
    have hneg : FinitePlace.mk q (-b) ≤ 1 := by
      simpa only [FinitePlace.mk_apply, map_neg, norm_neg] using hb
    simp only [m, ite_eq_right hq, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    rw [← map_one (q.valuation F)]
    apply idealBall_compare
    rw [map_one, sub_eq_add_neg]
    exact (map_add_le_max (FinitePlace.mk q) x (-b)).trans (max_le (hx _ hv) hneg)
  obtain ⟨a, ha⟩ : x-b ∈ (algebraMap (𝓞 F) F).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro q
    exact (hval q).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp)
  refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ?_, ha⟩
  rw [ht]
  apply mem_prod_prime_powers
  intro q hq
  apply (q.intValuation_le_pow_iff_mem a (n q)).mp
  rw [← q.valuation_of_algebraMap (K := F)]
  have h := hval q
  rw [← ha] at h
  simpa only [m, ite_eq_left hq] using h

end Q484.Division
