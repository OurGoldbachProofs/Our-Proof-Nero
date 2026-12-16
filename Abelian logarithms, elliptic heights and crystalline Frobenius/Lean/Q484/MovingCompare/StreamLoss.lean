import Q484.Scales.CoordinateRatio
import Q484.Smooth.GridPhysicalExactFamily
import Q484.Upper.ActualLoss
import Q484.Upper.CoordinateBudget

namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Q484.Upper Q484.Compression Q484.Readout Filter
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem stream_loss {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ᶠ i in atTop,
      let N := (m i)^k
      let s := gridS k (m i)
      let x := gridY (m i)
      ∀ [NeZero N] {H n J : ℕ} {σ Λ I : Type} [Fintype σ] [DecidableEq σ]
        [Fintype Λ] [DecidableEq Λ] [Fintype I] (W : Type) [Fintype W] [DecidableEq W]
        (full : Finset σ)
        (_ : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (_ : I ≃ Fin H × (↥full → Fin (m i) × Λ)),
        n = d^k * full.card → m i * Fintype.card Λ = N^(d^k) →
        0 < Fintype.card I → ∀ r : ℕ,
        (r : ℝ) / Fintype.card I ≤ (smoothR (m i)^18)⁻¹ →
        let X := (RetainedBox full (m i) J × (↥full → Λ)) × W
        let loss := fun u : ℤ =>
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin (m i) × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m i))) +
            k * (3 * 2^k) * r * N
        ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
          (loss u : ℝ) ≤ ((Fintype.card I : ℝ) / smoothR (m i)^10) * N := by
  filter_upwards [scale.coordinate_ratio_grid hk] with i h
  intro N s x nz H n J σ Λ I _ _ _ _ _ W _ _ full idx e hn hm hI r hr X loss
  let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full (m i) J Λ) W) idx
  have budget := (coordinateBudget full e e₀ hn hm hI
    (2^(s-1)*⌊x^3/2⌋₊) r ((Fintype.card I : ℝ) / smoothR (m i)^10)).mpr
    (h r (Fintype.card I) hI hr)
  exact actualLoss (n := n) (s := s) (m := m i) (k := k) (N := N) x _ H
    (Fintype.card (↥full → Fin (m i) × Λ)) (Fintype.card (X × (Fin k → Fin N))) r
    (2^(s-1)*⌊x^3/2⌋₊) le_rfl budget

end Q484.MovingCompare
