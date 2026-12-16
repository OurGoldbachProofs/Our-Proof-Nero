import Q484.Tubes.ProjectiveCount
import Q484.Tubes.Strip

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.ChartFull
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes

noncomputable def edgeRows {H : Type} [Fintype H] {d N : ℕ}
    (grid : H ≃ (Fin d → Fin N)) (eps : ℝ) : Finset H := by
  classical
  exact Finset.univ.filter fun j => ∃ k, (grid j k).val / (N : ℝ) ≤ eps ∨
    1 - eps ≤ (grid j k).val / (N : ℝ)

noncomputable def enlargedRows {H : Type} [Fintype H] {d N : ℕ}
    (grid : H ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a eps : ℝ) : Finset H := by
  classical
  exact polarRows grid f b a eps ∪ edgeRows grid eps

private theorem inverse_le {R c u : ℝ} (hR : 1 ≤ R) (hu : u ≤ c) :
    (R ^ c)⁻¹ ≤ (R ^ u)⁻¹ := by
  have hr := zero_le_one.trans hR
  rw [← Real.rpow_neg hr, ← Real.rpow_neg hr]
  exact Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hu)

theorem enlarged_fraction {H : Type} [Fintype H] {d N : ℕ}
    (grid : H ≃ (Fin d → Fin N)) (f : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℝ) (a eps C u : ℝ) (hN : 0 < N) (hC : 0 ≤ C)
    (hm : 1 / (N : ℝ) ≤ eps) (he : eps ≤ u)
    (hp : (polarRows grid f b a eps).card ≤ ⌊C * u * (N : ℝ)^d⌋₊) :
    ((enlargedRows grid f b a eps).card : ℝ) / (N : ℝ)^d ≤ (C + 4 * d) * u := by
  classical
  have hd : 0 ≤ eps := le_trans (by positivity) hm
  have hu := hd.trans he
  have hpol := (Nat.le_floor_iff (by positivity : 0 ≤ C * u * (N : ℝ)^d)).mp hp
  have hed := archGrid_strip_fraction hN grid eps hd (edgeRows grid eps)
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have hc : ((enlargedRows grid f b a eps).card : ℝ) ≤
      (polarRows grid f b a eps).card + ((edgeRows grid eps).card : ℝ) := by
    unfold enlargedRows
    exact_mod_cast Finset.card_union_le (polarRows grid f b a eps) (edgeRows grid eps)
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
  rw [add_div, add_mul]
  refine add_le_add ((div_le_iff₀ (by positivity)).mpr hpol) (hed.trans ?_)
  calc
    _ ≤ 2 * (d : ℝ) * (u + u) :=
      mul_le_mul_of_nonneg_left (add_le_add he (hm.trans he)) (by positivity)
    _ = _ := by ring


variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
theorem projective_tube_fraction
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {Idx : Type} [Fintype Idx]
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin (g+1) → Fin N)),
      ((enlargedRows grid (fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i)
        b a eps).card : ℝ) / (N : ℝ)^(g+1) ≤ C * (R ^ B)⁻¹ := by
  obtain ⟨c,C,hc,hC,h⟩ := projective_polar_count hexp hs t basis comparison inc e i hi b B hB
  refine ⟨max c B, C + 4 * ((g+1 : ℕ) : ℝ), hc.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro N R eps hN hR he hm a ha H _ grid
  exact enlarged_fraction grid _ b a eps C _ hN hC hm
    (he.trans (inverse_le hR (le_max_right _ _)))
    (h N R eps hN hR (he.trans (inverse_le hR (le_max_left _ _))) hm a ha H grid)

end Q484.ChartFull
