import Q484.Signed.SigmaProduct
import Q484.Signed.CMSigmaLog

namespace Q484.Signed
open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]

theorem sigma_residual_data (log : K → K)
    (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
    (l μ : K) (n : ℕ) :
    ∀ᶠ z : K in 𝓝 0, ∀ S s R : K,
      ‖S - l * z‖ < ‖l * z‖ → ‖s - z‖ < ‖z‖ →
      S ^ 2 = R * s ^ (2 * n) * NormedSpace.exp (-l * μ * z ^ 2) →
      ‖NormedSpace.exp (-l * μ * z ^ 2) - 1‖ < 1 →
      S ≠ 0 ∧ R ≠ 0 ∧ s ≠ 0 ∧ NormedSpace.exp (-l * μ * z ^ 2) ≠ 0 ∧
      S ^ 2 = R * s ^ (2 * n) * NormedSpace.exp (-l * μ * z ^ 2) ∧
      log (NormedSpace.exp (-l * μ * z ^ 2)) = -l * μ * z ^ 2 := by
  have ht : Tendsto (fun z : K => -l * μ * z ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : K => -l * μ * z ^ 2) := by fun_prop
    simpa using hc.tendsto (0 : K)
  filter_upwards [ht.eventually hexp] with z hz
  intro S s R hS hs sig he
  have ne (a b : K) (h : ‖a - b‖ < ‖b‖) : a ≠ 0 := by
    intro ha
    rw [ha, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  have nS := ne _ _ hS
  refine ⟨nS, ?_, ne _ _ hs, ne _ 1 (by simpa only [norm_one] using he), sig, hz⟩
  intro hR
  apply pow_ne_zero 2 nS
  rw [sig, hR, zero_mul, zero_mul]

theorem sigma_residual_of_series {P Q : Type*} (log : K → K)
    (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
    (l μ : K) (n : ℕ) (src : K → P → Prop) (tgt : K → Q → Prop)
    (f : P → Q) (R : P → K) (source target : PowerSeries K)
    (hdisc : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ p, src z p →
      ∃ q : Q, q = f p ∧ tgt (l * z) q ∧ ∃ S s : K,
      SeriesValue (l * z) target S ∧ SeriesValue z source s ∧
      ‖S - l * z‖ < ‖l * z‖ ∧ ‖s - z‖ < ‖z‖ ∧
      S ^ 2 = R p * s ^ (2 * n) * NormedSpace.exp (-l * μ * z ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * z ^ 2) - 1‖ < 1) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ p, src z p →
      tgt (l * z) (f p) ∧ ∃ S s e : K,
      SeriesValue (l * z) target S ∧ SeriesValue z source s ∧
      e = NormedSpace.exp (-l * μ * z ^ 2) ∧
      S ≠ 0 ∧ R p ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
      S ^ 2 = R p * s ^ (2 * n) * e ∧ log e = -l * μ * z ^ 2 := by
  filter_upwards [hdisc, sigma_residual_data log hexp l μ n] with z h hz
  intro nz p hp
  obtain ⟨q, rfl, hq, S, s, vS, vs, hS, hs, sig, he⟩ := h nz p hp
  exact ⟨hq, S, s, _, vS, vs, rfl, hz S s (R p) hS hs sig he⟩

theorem sigma_residual_den {log : K → K} {l μ z D S R d s e : K} {n : ℕ}
    (hd : d ≠ 0) (den : D ^ 2 = R * d ^ (2 * n))
    (h : S ≠ 0 ∧ R ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
      S ^ 2 = R * s ^ (2 * n) * e ∧ log e = -l * μ * z ^ 2) :
    D ≠ 0 ∧ S ≠ 0 ∧ R ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
    D ^ 2 = R * d ^ (2 * n) ∧ S ^ 2 = R * s ^ (2 * n) * e ∧
    log e = -l * μ * z ^ 2 := by
  obtain ⟨hS, hR, hs, he, sig, hlog⟩ := h
  refine ⟨?_, hS, hR, hd, hs, he, den, sig, hlog⟩
  intro hD
  apply mul_ne_zero hR (pow_ne_zero (2 * n) hd)
  rw [← den, hD]
  simp

end Q484.Signed
