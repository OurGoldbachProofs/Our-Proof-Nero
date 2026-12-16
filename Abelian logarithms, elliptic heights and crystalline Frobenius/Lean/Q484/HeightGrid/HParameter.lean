import Q484.HeightGrid.HExp
import Q484.HeightGrid.HUnit

namespace Q484.HeightGrid
open PowerSeries
noncomputable section

variable {K : Type*} [NormedField K] {X₀ Y₀ : PowerSeries K} {B : ℝ}

def hParameter (X₀ Y₀ : PowerSeries K) := X * X₀ * Y₀⁻¹
def hQInv (X₀ : PowerSeries K) := X^2 * X₀⁻¹
def hRInv (Y₀ : PowerSeries K) := C (-(2 : K)⁻¹) * (X^3 * Y₀⁻¹)

@[simp] theorem hParameter_zero : constantCoeff (hParameter X₀ Y₀) = 0 := by simp [hParameter]
@[simp] theorem hQInv_zero : constantCoeff (hQInv X₀) = 0 := by simp [hQInv]
@[simp] theorem hRInv_zero : constantCoeff (hRInv Y₀) = 0 := by simp [hRInv]

theorem hParameter_identities (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1) :
    hParameter X₀ Y₀ * Y₀ = X * X₀ ∧ hQInv X₀ * X₀ = X^2 ∧
    hRInv Y₀ * Y₀ = C (-(2 : K)⁻¹) * X^3 := by
  have hX : constantCoeff X₀ ≠ 0 := hx.trans_ne one_ne_zero
  have hY : constantCoeff Y₀ ≠ 0 := hy.trans_ne one_ne_zero
  simp only [hParameter, hQInv, hRInv, mul_assoc, PowerSeries.inv_mul_cancel X₀ hX,
    PowerSeries.inv_mul_cancel Y₀ hY, mul_one, and_self]

private theorem hParameter_linear (c : K) (hc : ‖c‖ ≤ B) (hB : 0 ≤ B) (n : ℕ) :
    ‖coeff n (C c * X)‖ ≤ B^n := by
  rw [coeff_C_mul]
  by_cases h : n = 1
  · simpa [h] using hc
  simpa [coeff_X, h, Ne.symm h] using pow_nonneg hB n

variable [IsUltrametricDist K]

theorem hParameter_bound (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (hB : 1 ≤ B) (h₂ : ‖(2 : K)⁻¹‖ ≤ B)
    (hX : ∀ n, ‖coeff n X₀‖ ≤ B^n) (hY : ∀ n, ‖coeff n Y₀‖ ≤ B^n) :
    (∀ n, ‖coeff n (hParameter X₀ Y₀)‖ ≤ B^n) ∧
    (∀ n, ‖coeff n (hQInv X₀)‖ ≤ B^n) ∧
    (∀ n, ‖coeff n (hRInv Y₀)‖ ≤ B^n) := by
  have hb := zero_le_one.trans hB
  have hq : ∀ n, ‖coeff n (X : PowerSeries K)‖ ≤ B^n := by
    simpa using hParameter_linear (1 : K) (by simpa using hB) hb
  have hq₂ : ∀ n, ‖coeff n ((X : PowerSeries K)^2)‖ ≤ B^n := by
    simpa only [pow_two] using hSeries_mul_bound hq hq hb
  have hi := hSeries_inv_bound hy hY hb
  refine ⟨hSeries_mul_bound (hSeries_mul_bound hq hX hb) hi hb,
    hSeries_mul_bound hq₂ (hSeries_inv_bound hx hX hb) hb, ?_⟩
  have he : hRInv Y₀ = (C (-(2 : K)⁻¹) * X) * (X^2 * Y₀⁻¹) := by
    unfold hRInv
    ring
  rw [he]
  exact hSeries_mul_bound (hParameter_linear _ (by rw [norm_neg]; exact h₂) hb)
    (hSeries_mul_bound hq₂ hi hb) hb

theorem hParameter_geometric (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (hB : 0 ≤ B) (hX : ∀ n, ‖coeff n X₀‖ ≤ B^n) (hY : ∀ n, ‖coeff n Y₀‖ ≤ B^n) :
    let R := max (max 1 B) ‖(2 : K)⁻¹‖
    (∀ n, ‖coeff n (hParameter X₀ Y₀)‖ ≤ R^n) ∧
    (∀ n, ‖coeff n (hQInv X₀)‖ ≤ R^n) ∧
    (∀ n, ‖coeff n (hRInv Y₀)‖ ≤ R^n) := by
  intro R
  have hBR : B ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  exact hParameter_bound hx hy ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
    (fun n => (hX n).trans (pow_le_pow_left₀ hB hBR n))
    (fun n => (hY n).trans (pow_le_pow_left₀ hB hBR n))

theorem hParameter_point {A : ℝ} (x y : K)
    (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (hB : 1 ≤ B) (h₂ : ‖(2 : K)⁻¹‖ ≤ B)
    (hX : ∀ n, ‖coeff n X₀‖ ≤ B^n) (hY : ∀ n, ‖coeff n Y₀‖ ≤ B^n)
    (hA : 1 ≤ A) (hpx : ‖x‖ ≤ A) (hpy : ‖y‖ ≤ A) :
    constantCoeff (hUnit (C y * hRInv Y₀) (C x * hQInv X₀)) = -1 ∧
    ∀ n, ‖coeff n (hUnit (C y * hRInv Y₀) (C x * hQInv X₀))‖ ≤ (A*B)^n := by
  obtain ⟨_,hq,hr⟩ := hParameter_bound hx hy hB h₂ hX hY
  exact hUnit_point x y _ _ hRInv_zero hQInv_zero hA (zero_le_one.trans hB) hpx hpy hr hq

end
end Q484.HeightGrid
