import Q484.QuantFull.GridCorrected

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant Q484.Criterion MvPolynomial
open scoped Matrix

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u d : ℕ} {E : ℝ} {z : ι → K}

private theorem jet_unshear (F : Type) [Field F] (v y : ι → F) :
    (jetMatrix v).adjugate *ᵥ (jetMatrix y *ᵥ jetDirection ι F) =
      coordinateShear v (coordinateShear (-y) (jetDirection ι F)) := by
  have h : jetMatrix y *ᵥ jetDirection ι F =
      jetMatrix v *ᵥ coordinateShear v (coordinateShear (-y) (jetDirection ι F)) := by
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec]
    funext i
    rcases i with (_ | i | ij)
    · rfl
    · change (0 : F) + 1 * (-y i) = 0 + 1 * (-y i) + 1 * v i + 1 * (-v i)
      ring
    · rfl
  rw [h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, jetMatrix_det, one_smul,
    Matrix.one_mulVec]

private theorem jet_den (F : Type) [Field F] [CharZero F]
    (k : ℕ) (w a : ι → ℤ) (f : MvPolynomial ι ℤ) (ha : eval a f ≠ 0)
    (j : Fin k → Letter ι) :
    ((eval a f).natAbs : F) * aeval (fun i => (w i : F))
      (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ)
        (MvPolynomial.map (algebraMap ℤ ℚ) f) j) ∈ (integralClosure ℤ F).toSubring := by
  let S := (integralClosure ℤ F).toSubring
  have hzint (a : ℤ) : (a : F) ∈ S := by
    exact (integralClosure ℤ F).algebraMap_mem a
  have he (v : ι → ℤ) (g : MvPolynomial ι ℤ) :
      aeval (fun i => (v i : F)) (MvPolynomial.map (algebraMap ℤ ℚ) g) = (eval v g : F) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
    | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp, eval_X, Int.cast_mul]
  have h₀ (i : Letter ι) : jetDirection ι F i ∈ S := by
    rcases i with (_ | i | ij)
    · exact S.one_mem
    · exact S.zero_mem
    · change (1 : Matrix ι ι F) ij.1 ij.2 ∈ S
      rw [Matrix.one_apply]
      split
      · exact S.one_mem
      · exact S.zero_mem
  have h₁ (i : Letter ι) :
      coordinateShear (fun l => (w l : F))
        (coordinateShear (-(fun l => (a l : F))) (jetDirection ι F)) i ∈ S := by
    rcases i with (_ | i | ij)
    · exact S.one_mem
    · change (0 : F) + 1 * (-(a i : F)) + 1 * (w i : F) ∈ S
      simp only [one_mul, zero_add]
      exact S.add_mem (S.neg_mem (hzint _)) (hzint _)
    · exact h₀ (.inr (.inr ij))
  have hn : (eval a f : F) ≠ 0 := by exact_mod_cast ha
  have hv := congrFun (jetTensor_evaluate k a (MvPolynomial.map (algebraMap ℤ ℚ) f)
    (fun i => (w i : F))) j
  simp only [polyH, jetMatrix_det, one_pow, one_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, he, jet_unshear] at hv
  rw [hv]
  have clear (x y : F) (hx : x ∈ S) (hy : y ∈ S) :
      ((eval a f).natAbs : F) * (x - (eval w f : F) / (eval a f : F) * y) ∈ S := by
    have hz : (eval a f : F) * (x - (eval w f : F) / (eval a f : F) * y) ∈ S := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn]
      exact S.sub_mem (S.mul_mem (hzint _) hx) (S.mul_mem (hzint _) hy)
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 (eval a f) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.cast_neg, neg_mul]
      exact S.neg_mem hz
  exact clear _ _ (S.prod_mem fun i _ => h₀ (j i)) (S.prod_mem fun i _ => h₁ (j i))

theorem gridJetDen (B F : Type) [Field B] [CharZero B] [Field F] [CharZero F] [Algebra B F]
    (x : QuantitativeInput r u E z) (n : ℕ) (e : Fin d ≃ Letter ι) :
    let c₀ := (eval (x.a n) (x.f n)).natAbs
    0 < c₀ ∧ ∀ (w : ι → ℤ) j, (c₀ : F) * eval (fun a => (w a : F))
      (MvPolynomial.map (algebraMap B F) (gridJets B x n e j)) ∈
        (integralClosure ℤ F).toSubring := by
  intro c₀
  refine ⟨Int.natAbs_pos.mpr (x.hne n), ?_⟩
  intro w j
  have hc : (algebraMap B F).comp (algebraMap ℚ B) = algebraMap ℚ F := Subsingleton.elim _ _
  unfold gridJets
  rw [map_map, hc, ← eval₂_eq_eval_map, ← aeval_def]
  exact jet_den F _ w (x.a n) (x.f n) (x.hne n) (wordEquiv _ e j)

end Q484.QuantTheta

