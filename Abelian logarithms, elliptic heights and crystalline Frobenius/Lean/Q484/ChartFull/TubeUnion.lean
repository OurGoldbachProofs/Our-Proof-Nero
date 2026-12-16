import Q484.ChartFull.TubeFamily

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.ChartFull
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes

set_option maxHeartbeats 4000000 in
theorem simultaneous_tube_fraction {K : Type} [Field K] [Fintype (K →+* ℂ)]
    {A : AbelianVariety K} (E : VectorExtension A) {J : Type} [Fintype J]
    {Idx : J → Type} [∀ j, Fintype (Idx j)]
    (e : ∀ j, A.variety.left ⟶ space (Idx j) K) (i : ∀ j, Idx j)
    (hi : ∀ j, (e j) ⁻¹ᵁ U K (i j) ≠ ⊥)
    {g : ℕ} (f : J → (K →+* ℂ) → (Fin (g+1) → ℝ) → ℝ)
    (b : J → (K →+* ℂ) → Fin (g+1) → ℝ)
    (realize : ∀ j, ∀ σ : K →+* ℂ, letI : Algebra K ℂ := σ.toAlgebra
      ∃ (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
        (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
        (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ]
          lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
        complexExponential E exp ∧ Function.Surjective exp ∧
        (∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) =
          (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) ∧
        f j σ = (fun x => projectiveNorm (projectPoint E (e j) (label exp basis comparison x)) (i j)))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (σ : K →+* ℂ) (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : J → H ≃ (Fin (g+1) → Fin N)) (s : Finset H),
      (∀ x ∈ s, ∃ j, x ∈ enlargedRows (grid j) (f j σ) (b j σ) a eps) →
      (s.card : ℝ) / (N : ℝ)^(g+1) ≤ C * (R ^ B)⁻¹ := by
  classical
  choose c C hc hC h using fun j =>
    all_complex_tube_fraction E (e j) (i j) (hi j) (f j) (b j) (realize j) B hB
  have hn : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => (hc j).le
  refine ⟨1 + ∑ j, c j, ∑ j, C j, by positivity, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro σ N R eps hN hR he hm a ha H _ grid s hs
  let bad := fun j => enlargedRows (grid j) (f j σ) (b j σ) a eps
  have cover : s ⊆ Finset.univ.biUnion bad := by
    intro x hx
    obtain ⟨j,hj⟩ := hs x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  have count : (s.card : ℝ) ≤ ∑ j, ((bad j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
  refine (div_le_div_of_nonneg_right count (by positivity)).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hr := zero_le_one.trans hR
  have hc' : c j ≤ 1 + ∑ k, c k :=
    (Finset.single_le_sum (fun k _ => (hc k).le) hj).trans
      (le_add_of_nonneg_left zero_le_one)
  refine h j σ N R eps hN hR ?_ hm a ha H (grid j)
  refine he.trans ?_
  rw [← Real.rpow_neg hr, ← Real.rpow_neg hr]
  exact Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hc')

end Q484.ChartFull


namespace Q484.ChartFull
open Q484.Tubes

theorem wide_retained {H : Type} [Fintype H] {d N : ℕ}
    (grid : H ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a eps : ℝ) (heps : 0 ≤ eps) {x : H}
    (hx : x ∉ enlargedRows grid f b a (8 * eps)) :
    (∀ k, 8 * eps < (grid x k).val / (N : ℝ) ∧
      (grid x k).val / (N : ℝ) < 1 - 8 * eps) ∧
    ∀ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ eps →
      dist (fun k => (grid x k).val / (N : ℝ)) y ≤ eps → 4 * eps < f (y + t • b) := by
  classical
  unfold enlargedRows at hx
  rw [Finset.mem_union, not_or] at hx
  constructor
  · intro k
    have he : ¬ ((grid x k).val / (N : ℝ) ≤ 8 * eps ∨
        1 - 8 * eps ≤ (grid x k).val / (N : ℝ)) :=
      fun h => hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, h⟩)
    exact ⟨lt_of_not_ge (not_or.mp he).1, lt_of_not_ge (not_or.mp he).2⟩
  · intro y t ht hy
    exact lt_of_le_of_lt (by linarith : 4 * eps ≤ 8 * eps)
      (retained grid f b a (8 * eps) hx.1 y t (by linarith) (by linarith))

theorem wide_width {R c : ℝ} (hR : 8 ≤ R) :
    8 * (R ^ (c + 1))⁻¹ ≤ (R ^ c)⁻¹ := by
  have hr : 0 < R := by linarith
  rw [Real.rpow_add hr, Real.rpow_one, mul_inv]
  calc
    _ ≤ R * ((R ^ c)⁻¹ * R⁻¹) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by field_simp

end Q484.ChartFull

