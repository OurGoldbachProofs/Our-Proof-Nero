import Q484.Local.FullBall
import Q484.Local.ReindexCorrection

namespace Q484.Local
open NumberField Module
variable {F : Type*} [Field F] [NumberField F] {t : ℕ}

/-- Both embeddings of a complex place have the same real centre. -/
theorem rowLagrange_ofReal (S : Finset (Fin t)) (c : ℕ) (h : Fin c) (j : Fin t) :
    (rowLagrange (rowNode ℝ) S c h j : ℂ) = rowLagrange (rowNode ℂ) S c h j := by
  have hp : (rowBasis (rowNode ℝ) S j).map Complex.ofRealHom =
      rowBasis (rowNode ℂ) S j := by
    simp [rowBasis, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, rowNode]
  by_cases hj : j ∈ S
  · simp only [rowLagrange, Matrix.of_apply, if_pos hj]
    rw [← hp, Polynomial.coeff_map]
    rfl
  · simp [rowLagrange, hj]

/-- Lines 936–944. Entrywise selection with one set of radii and
common exceptional rows. The resulting matrix carries no place,
frequency or polynomial-coefficient index. -/
theorem commonApproximant (fw : fullBallApproximation F) (r : Finset (FinitePlace F))
    (badf : FinitePlace F → Finset (Fin t)) (bada : InfinitePlace F → Finset (Fin t))
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ) (B c : ℕ)
    (hs : ∀ l ∉ r, badf l = ∅)
    (hr : ∀ (l : FinitePlace F), l ∉ r → (l ((2 : F)^B))⁻¹ / Mf l = 1)
    (hv : ∀ (l : FinitePlace F), l ∈ r → ∃ x : F, x ≠ 0 ∧ l x = Mf l)
    (ha : ∀ l, 0 < Ma l)
    (budget : ballThreshold F ≤
      (∑ w : InfinitePlace F, (w.mult : ℝ) / finrank ℚ F * Real.log ((Ma w)⁻¹)) +
        ∑ v ∈ r, Real.log ((v ((2 : F)^B))⁻¹ / Mf v) / finrank ℚ F) :
    ∃ V : Matrix (Fin c) (Fin t) F,
      (∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (badf l) c h j - V h j) ≤
        (l ((2 : F) ^ B))⁻¹ / Mf l) ∧
      ∀ (l : InfinitePlace F) h j, ‖rowLagrange (rowNode ℂ) (bada l) c h j -
        l.embedding (V h j)‖ ≤ (Ma l)⁻¹ := by
  classical
  have hval (l : FinitePlace F) (hl : l ∈ r) :
      ∃ b : F, b ≠ 0 ∧ l b = (l ((2 : F)^B))⁻¹ / Mf l := by
    obtain ⟨x,hx,h⟩ := hv l hl
    refine ⟨((2 : F)^B)⁻¹ / x, div_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num))) hx, ?_⟩
    rw [map_div₀, map_inv₀, h]
  have hentry (h : Fin c) (j : Fin t) := fw r
    (fun l => rowLagrange (rowNode F) (badf l) c h j)
    (fun l => (l ((2 : F)^B))⁻¹ / Mf l)
    (fun l => rowLagrange (rowNode ℝ) (bada l) c h j)
    (fun l => (Ma l)⁻¹) hval (fun l => inv_pos.mpr (ha l)) budget
  choose V hout hfin hinf using hentry
  refine ⟨Matrix.of V, ?_, ?_⟩
  · intro l h j
    rw [Matrix.of_apply]
    by_cases hl : l ∈ r
    · exact (l.val.map_sub _ _).le.trans (hfin h j l hl)
    · rw [hs l hl, hr l hl]
      simpa only [rowLagrange, Matrix.of_apply, Finset.notMem_empty, if_false, zero_sub,
        show ∀ x : F, l (-x) = l x from fun x => l.val.map_neg x] using hout h j l hl
  · intro l h j
    rw [Matrix.of_apply, norm_sub_rev, ← rowLagrange_ofReal]
    exact hinf h j l

end Q484.Local
