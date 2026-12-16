import Q484.QuantFull.PairRing

namespace Q484.QuantTheta.PairRing
open MvPolynomial

variable {K F V : Type*} [CommSemiring K] [NormedField F] [IsUltrametricDist F]
    {ε H : ℝ}

private theorem pair_sum_bound {T : Type*} (s : Finset T) (g : T → F)
    (hH : 0 ≤ H) (hg : ∀ t ∈ s, ‖g t‖ ≤ H) : ‖∑ t ∈ s, g t‖ ≤ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hH
  | @insert a s ha ih =>
    have ultra (a b : F) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
      simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (a+b) b 0
    rw [Finset.sum_insert ha]
    exact (ultra _ _).trans (max_le (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

theorem eval_sub_norm (hε : 0 ≤ ε) (hH : 0 ≤ H) (σ : K →+* F) (f : MvPolynomial V K)
    (x y : V → F) (hc : ∀ t ∈ f.support, ‖σ (f.coeff t)‖ ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hd : ∀ i, ‖x i-y i‖ ≤ ε) :
    ‖eval₂Hom σ x f - eval₂Hom σ y f‖ ≤ H*ε := by
  classical
  change ‖eval₂ σ x f - eval₂ σ y f‖ ≤ H*ε
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine pair_sum_bound _ _ (mul_nonneg hH hε) ?_
  intro t ht
  rw [← mul_sub, norm_mul]
  refine mul_le_mul (hc t ht) ?_ (norm_nonneg _) hH
  have h := sub_norm hε (∏ i ∈ t.support, (mk hε (x i) (y i) (hx i) (hy i) (hd i)) ^ t i)
  simpa only [Finsupp.prod, map_prod, map_pow, fst_mk, snd_mk] using h

theorem eval_map_sub_norm (hε : 0 ≤ ε) (hH : 0 ≤ H) (σ : K →+* F) (f : MvPolynomial V K)
    (x y : V → F) (hc : ∀ t ∈ f.support, ‖σ (f.coeff t)‖ ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hd : ∀ i, ‖x i-y i‖ ≤ ε) :
    ‖eval x (MvPolynomial.map σ f) - eval y (MvPolynomial.map σ f)‖ ≤ H*ε := by
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map]
  exact eval_sub_norm hε hH σ f x y hc hx hy hd

#print axioms eval_sub_norm
end Q484.QuantTheta.PairRing
