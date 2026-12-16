import Q484.Criterion.ConjugatePlaces

namespace Q484.Division

open NumberField Module Q484.Criterion

variable {F : Type} [Field F] [NumberField F]

theorem arch_weight_sum (r : (F →ₐ[ℚ] ℂ) → ℝ)
    (hr : ∀ σ, r (conjEmbedding σ) = r σ) :
    (∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F * r w.embedding.toRatAlgHom) =
      ∑ σ : F →ₐ[ℚ] ℂ, 1 / (finrank ℚ F : ℝ) * r σ := by
  classical
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ)
    (fun φ => 1 / (finrank ℚ F : ℝ) * r φ.toRatAlgHom)
    (fun σ => 1 / (finrank ℚ F : ℝ) * r σ) (fun _ => rfl)]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun φ : F →+* ℂ => 1 / (finrank ℚ F : ℝ) * r φ.toRatAlgHom)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (φ : F →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      1 / (finrank ℚ F : ℝ) * r φ.toRatAlgHom =
        1 / (finrank ℚ F : ℝ) * r w.embedding.toRatAlgHom := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases InfinitePlace.embedding_mk_eq φ with h | h
    · rw [h]
    · rw [h]
      exact congrArg (fun x => 1 / (finrank ℚ F : ℝ) * x) (hr φ.toRatAlgHom).symm
  rw [Finset.sum_congr rfl he, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  ring

theorem arch_cost (d : ℕ) (hd : 0 < d) (r : (F →ₐ[ℚ] ℂ) → ℝ)
    (hr : ∀ σ, r (conjEmbedding σ) = r σ) :
    (∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F *
      Real.log ((d : ℝ) * (2 : ℝ) ^ r w.embedding.toRatAlgHom)) =
      Real.log d + Real.log 2 * ∑ σ : F →ₐ[ℚ] ℂ, 1 / (finrank ℚ F : ℝ) * r σ := by
  have hdeg : (finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
  have hw : ∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hdeg]
  rw [← arch_weight_sum r hr, ← one_mul (Real.log d), ← hw, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

end Q484.Division
