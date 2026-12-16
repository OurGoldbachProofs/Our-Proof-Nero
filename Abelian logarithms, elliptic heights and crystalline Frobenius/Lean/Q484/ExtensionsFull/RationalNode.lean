import Q484.ExtensionsFull.SharpCoordinates
import Q484.MovingCompare.Basis
import Q484.MovingCompare.BasisTile
import Q484.Criterion.ColumnSplit
import Q484.Criterion.ColumnRange

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Stopping Q484.MovingCompare Q484.Scales Filter
open scoped Classical

theorem rationalNode {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
    (k d : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop,
    let m := seq j
    let D := deg j
    let N := m^k
    let I := Fin k → Fin d
    ∀ (S : AddSubgroup (I → ZMod N)) (x : I → ℂ) (ε : ℝ)
      (W : Submodule ℚ (I → ℚ)) (enum : Fin (d^k) ≃ I),
    S.index = m → satisfies S D η W →
    Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ I)
      (complexSpace W : Set (EuclideanSpace ℂ I)) ≤ ε →
    (∀ i, ‖x i‖ + ε ≤ (2:ℝ)^m) →
    ∃ (w : ℕ) (A : Matrix I (Fin w) ℤ) (B : Matrix (Fin w) I ℤ) (u : Fin w → ℂ),
    0 < w ∧ w ≤ d^k ∧ B * A = 1 ∧ (∀ i, ‖u i‖ ≤ (2:ℝ)^(m^2)) ∧
    (∀ g, ‖x g - ∑ i, (A g i : ℂ)*u i‖ ≤ ε) ∧
    (D:ℝ)^(η + 2*exponent d k*k*(w:ℝ)) * (∏ i, ‖fun y => A (enum y) i‖) ≤
      ((S ⊔ (ColumnMap N A).range).index : ℝ) := by
  filter_upwards [target_coeff_scale h (d^k) 0, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_ge_atTop 1)] with j coeff hm hD
  intro m D N I S x ε W enum hi budget dist size
  obtain ⟨w,hw,v,hprod,hv⟩ := basis_bound hm hi (by exact_mod_cast hD) hη.le budget
  obtain ⟨A,B,hA,hBA,span⟩ := columnSplit W v
  have width := lattice_width v
  obtain ⟨u,hu,he⟩ := sharp_bounded_coordinates v A B hA hBA hv
    (WithLp.toLp 2 x) dist size (coeff.2 w width)
  refine ⟨w,A,B,u,hw,width,hBA,hu,he,?_⟩
  have hn (i : Fin w) : ‖fun y => A (enum y) i‖ ≤ ‖(v i).val‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro y
    rw [hA]
    exact norm_le_pi_norm (v i).val (enum y)
  rw [columnMap_range N A _ span]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => hn i))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hprod

#print axioms rationalNode
end Q484.ExtensionsFull

