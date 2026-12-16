import Q484.Quant.Cost
import Q484.Quant.Clear
import Q484.Quant.Eval
import Q484.Quant.Transfer

namespace Q484.Quant

open MvPolynomial

variable {ι M : Type*} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]

/-- Uniformity in the coefficient field, with embeddings through a common
algebraic closure. The input measure is the integral case at degree d*r. -/
theorem number_field_measure (l : ι → M) (r d : ℕ) {E c : ℝ}
    (he : 0 < E) (hc : 0 < c)
    (hint : ∀ q : MvPolynomial ι ℤ, q ≠ 0 → q.totalDegree ≤ d * r →
      ∀ X : ℝ, 2 ≤ X → (∀ m, |(q.coeff m : ℝ)| ≤ X) →
        0 < ‖eval l (MvPolynomial.map (algebraMap ℤ M) q)‖ ∧
        -Real.log ‖eval l (MvPolynomial.map (algebraMap ℤ M) q)‖ ≤
          (2 : ℝ) ^ (c * Real.log X ^ E)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {K L : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
        [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
        (e : L →+* M) (_ : L →+* ℂ) (i : K →ₐ[ℚ] L),
        Module.finrank ℚ K ≤ d → ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 →
          f.totalDegree ≤ r → 2 ≤ H → (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
          0 < ‖eval l (MvPolynomial.map (e.comp i.toRingHom) f)‖ ∧
          -Real.log ‖eval l (MvPolynomial.map (e.comp i.toRingHom) f)‖ ≤
            (2 : ℝ) ^ (A * Real.log H ^ E) := by
  classical
  obtain ⟨B,hB,hval⟩ := integral_eval_bound l r
  let N := normHeightExponent (Fintype.card ι) r d
  obtain ⟨A,hA,ht⟩ := transfer_cost hc he hB N d
  refine ⟨A,hA,?_⟩
  intro K L _ _ _ _ _ _ _ e ec i hd f H hf hr hH hw
  have hcard : Fintype.card (K →ₐ[ℚ] L) ≤ d := by
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd
  obtain ⟨D,_,hg,hdeg,hi,hbound⟩ := clearForNorm f hf hr hH hw
  let g := C (D : K) * f
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L) g hg hi hd hdeg
  have h1 : 1 ≤ H := by linarith
  have hX : 2 ≤ H ^ (N + 1) := by
    rw [pow_succ]
    exact hH.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ h1))
  obtain ⟨hp,hcost⟩ := hint q hq hqd _ hX (by
    intro m
    rw [← conjugateProduct_coeff_abs ec q g hmap m]
    exact (hbound (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom) hcard m).trans
      (pow_le_pow_right₀ h1 (Nat.le_succ N)))
  refine ht H _ _ hH (norm_nonneg _) hp ?_ hcost
  rw [conjugateProduct_eval e l q g hmap]
  let v := eval l (MvPolynomial.map (e.comp i.toRingHom) f)
  let factors := fun σ : K →ₐ[ℚ] L => eval l (MvPolynomial.map (e.comp σ.toRingHom) g)
  have hl := normProduct_loss Finset.univ i (Finset.mem_univ i) factors 1 (D : M) v
    (by simp) (by simpa using IsUltrametricDist.norm_intCast_le_one M (D : ℤ))
    (by simp [factors,g,v]) B (by
      intro σ _ _
      apply hval
      · rwa [normDegree_map]
      · intro m
        rw [coeff_map]
        exact map_isIntegral_int (e.comp σ.toRingHom) (hi m))
  rw [one_mul, Finset.card_univ] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hB ((Nat.sub_le _ _).trans hcard)) (norm_nonneg _))

end Q484.Quant
