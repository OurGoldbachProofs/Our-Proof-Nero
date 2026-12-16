import Q484.Arch.Series

namespace Q484.Readout
open Q484.Arch

variable {ι F : Type*} [Fintype ι] {r : ℝ}

/-- Equality on a single positive-radius polycircle determines every coefficient. -/
theorem series_unique (hr : 0 < r) (a b : (ι → ℕ) → ℂ) (f : (ι → ℂ) → ℂ)
    (ha : ∀ v : ι → ℂ, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => a k * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f v))
    (hb : ∀ v : ι → ℂ, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => b k * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f v)) :
    ∀ k, a k = b k := by
  let c := fun k : ι → ℕ => (a k - b k) * (r : ℂ) ^ (∑ i, k i)
  have hs (v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
      HasSum (fun k => c k * ∏ i, v i ^ k i) 0 := by
    simpa only [c, sub_mul, sub_self] using (ha v hv).sub (hb v hv)
  have hc : Summable (fun k => ‖c k‖) := by
    simpa using (hs (fun _ => 1) (by simp)).summable.norm
  intro k
  have h : ‖c k‖ ≤ 0 := polycircle_series_coeff_le c k (fun _ => 0) hc hs
    (fun _ _ => by simp)
  have he : c k = 0 := norm_le_zero_iff.mp h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hr'))

theorem series_unique_field [Field F] (σ : F →+* ℂ) (hr : 0 < r)
    (a b : (ι → ℕ) → F) (f : (ι → ℂ) → ℂ)
    (ha : ∀ v : ι → ℂ, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => σ (a k) * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f v))
    (hb : ∀ v : ι → ℂ, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => σ (b k) * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f v)) :
    ∀ k, a k = b k :=
  fun k => σ.injective (series_unique hr (fun j => σ (a j)) (fun j => σ (b j)) f ha hb k)

end Q484.Readout
