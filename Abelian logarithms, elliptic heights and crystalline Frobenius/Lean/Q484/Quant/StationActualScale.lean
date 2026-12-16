import Q484.Quant.StationSliceApply
import Q484.Quant.DiscPrecisionHeight
namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local Q484.Division Q484.Upper IsDedekindDomain
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Q484.Scales Q484.MovingCompare Filter

theorem station_actual_scale {ms Ds : ℕ → ℕ} (h : PaperScale ms Ds)
    {k : ℕ} (hk : 0 < k) {a₁ θ : ℝ} (ha : 0 < a₁) (ht : 0 < θ) (ht' : θ < 1) {C₀ : ℝ} (hC : 0 ≤ C₀) (B : ℝ) (l : ℕ)
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal] (hp₀ : Ideal.span {(p : ℤ)} ≠ ⊥)
    (d e : ℕ)
    {B₁ C₁ D₁ : ℝ} (hB₁ : C₀ + 3 ≤ B₁) (hc₁ : 0 ≤ C₁) (hd : B₁+C₁+3 < D₁) :
    let α := θ*a₁/2
    ∀ᶠ i in atTop,
    let m := ms i
    let u₀ := auxU k m
    let copies := u₀^100


    let γ := (sqrt (1 + 4 * (((u₀:ℝ)^20)⁻¹)^2) - 1) / 2
    let ε := ((u₀:ℝ)^100)⁻¹
    let accuracy := precision ((a₁+α)/2) m (Ds i)
    let radius := smoothR m
    let q := upperQ α m (Ds i)
    let a₀ := (2:ℝ)^(-((u₀:ℝ)^380))
    StationAtScale (ι := ι) (K := K) k p l e d m u₀ copies B C₀ B₁ C₁ D₁ γ ε accuracy radius q a₀ := by
  intro α
  have hb : 0 < B₁ := by linarith
  have hα : 0 < α := by unfold α; positivity
  have hαa : α ≤ a₁ := by unfold α; nlinarith [mul_lt_mul_of_pos_right ht' ha]
  have hPpos : 0 < (a₁ + α)/2 := by positivity
  filter_upwards [disc_precision_height_slice_nat (V := ι) h hk hα hαa l e (1+d+1) B C₀,
    disc_embedding_station h hk 100 (l*e+1) hPpos hC hB₁, disc_station_degree h l e B,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1), actual_trace_scale h hk ha ht ht' hC B l p hp₀ d e ι hb hc₁ hd] with i hnode hemb hfield hu₀ hh
  intro m u₀ copies γ ε accuracy radius q a₀
  exact station_slice_apply (ι := ι) (K := K) k p l e d m u₀ copies q B C₀ B₁ C₁ D₁ γ ε
    accuracy radius a₀ ((2:ℝ)^(-((u₀:ℝ)^350))) ((2:ℝ)^(m^4)) hC hB₁
    (Nat.pow_pos (show 0 < u₀ from hu₀)) (by simp only [copies, Nat.cast_pow, le_refl])
    le_rfl (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hh.1 hh.2.1 hfield hnode
    (hemb accuracy copies le_rfl le_rfl) hh.2.2.2

end Q484.Quant
