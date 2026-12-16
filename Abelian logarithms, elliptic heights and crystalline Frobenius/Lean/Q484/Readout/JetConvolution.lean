import Mathlib

namespace Q484.Readout

variable {d : ℕ} {F : Type} [Field F]

local instance jetAntidiagonal : Finset.HasAntidiagonal (Fin d → ℕ) where
  antidiagonal k := ((Finset.Iic k) ×ˢ (Finset.Iic k)).filter (fun ij => ij.1 + ij.2 = k)
  mem_antidiagonal := by
    intro k ij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨fun h => h.2, fun h => ⟨⟨le_self_add.trans_eq h, le_add_self.trans_eq h⟩, h⟩⟩

noncomputable def jetConvolution (a b : (Fin d → ℕ) → F) (k : Fin d → ℕ) : F :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, a ij.1 * b ij.2

theorem jetConvolution_hasSum (σ : F →+* ℂ) (a b : (Fin d → ℕ) → F)
    (w : Fin d → ℂ) {x y : ℂ}
    (ha : HasSum (fun k => σ (a k) * ∏ i, w i ^ k i) x)
    (hb : HasSum (fun k => σ (b k) * ∏ i, w i ^ k i) y) :
    HasSum (fun k => σ (jetConvolution a b k) * ∏ i, w i ^ k i) (x*y) := by
  have hp := (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm).hasSum
  rw [← tsum_mul_tsum_of_summable_norm ha.summable.norm hb.summable.norm,
    ha.tsum_eq, hb.tsum_eq] at hp
  convert hp.tsum_fiberwise (fun ij => ij.1 + ij.2) using 1
  funext k
  have he : ((fun ij : (Fin d → ℕ) × (Fin d → ℕ) => ij.1 + ij.2) ⁻¹' {k}) =
      (Finset.HasAntidiagonal.antidiagonal k : Set ((Fin d → ℕ) × (Fin d → ℕ))) := by
    ext ij
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
  let f := fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
    (σ (a ij.1) * ∏ i, w i ^ ij.1 i) * (σ (b ij.2) * ∏ i, w i ^ ij.2 i)
  change _ = ∑' ij : ↥((fun ij : (Fin d → ℕ) × (Fin d → ℕ) => ij.1 + ij.2) ⁻¹' {k}), f ij.val
  rw [he, tsum_fintype]
  refine Eq.trans ?_ (Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k) f).symm
  rw [jetConvolution, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  unfold f
  rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

end Q484.Readout





