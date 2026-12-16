import Q484.ChartFull.Tube

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.ChartFull
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes

set_option maxHeartbeats 4000000 in
theorem all_complex_tube_fraction {K : Type} [Field K] [Fintype (K →+* ℂ)]
    {A : AbelianVariety K} (E : VectorExtension A) {Idx : Type} [Fintype Idx]
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    {g : ℕ} (f : (K →+* ℂ) → (Fin (g+1) → ℝ) → ℝ)
    (b : (K →+* ℂ) → Fin (g+1) → ℝ)
    (realize : ∀ σ : K →+* ℂ, letI : Algebra K ℂ := σ.toAlgebra
      ∃ (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
        (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
        (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ]
          lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
        complexExponential E exp ∧ Function.Surjective exp ∧
        (∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) =
          (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) ∧
        f σ = (fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (σ : K →+* ℂ) (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin (g+1) → Fin N)),
      ((enlargedRows grid (f σ) (b σ) a eps).card : ℝ) / (N : ℝ)^(g+1) ≤ C * (R ^ B)⁻¹ := by
  classical
  have each (σ : K →+* ℂ) :
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
        eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
        ∀ a : ℝ, |a| ≤ 1 →
        ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin (g+1) → Fin N)),
        ((enlargedRows grid (f σ) (b σ) a eps).card : ℝ) / (N : ℝ)^(g+1) ≤ C * (R ^ B)⁻¹ := by
    letI : Algebra K ℂ := σ.toAlgebra
    obtain ⟨exp,basis,comparison,hexp,hs,inc,hf⟩ := realize σ
    rw [hf]
    exact projective_tube_fraction hexp hs
      (comparison.symm.trans (basis.baseChange ℂ).equivFun)
      basis comparison inc e i hi (b σ) B hB
  choose c C hc hC h using each
  have hn : 0 ≤ ∑ σ, c σ := Finset.sum_nonneg fun σ _ => (hc σ).le
  refine ⟨1 + ∑ σ, c σ, ∑ σ, C σ, by positivity, Finset.sum_nonneg (fun σ _ => hC σ), ?_⟩
  intro σ N R eps hN hR he hm a ha H _ grid
  have hr := zero_le_one.trans hR
  have hc' : c σ ≤ 1 + ∑ τ, c τ :=
    (Finset.single_le_sum (fun τ _ => (hc τ).le) (Finset.mem_univ σ)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hwidth : eps ≤ (R ^ c σ)⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg hr, ← Real.rpow_neg hr]
    exact Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hc')
  exact (h σ N R eps hN hR hwidth hm a ha H grid).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun τ _ => hC τ)
      (Finset.mem_univ σ)) (by positivity))

end Q484.ChartFull
