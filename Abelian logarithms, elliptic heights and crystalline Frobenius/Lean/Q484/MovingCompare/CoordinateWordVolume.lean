import Q484.MovingCompare.CoordinateLetterVolume
import Q484.MovingCompare.ShiftRank
import Q484.MovingCompare.TileBudget
namespace Q484.MovingCompare
open Q484.Tensor Real
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem coordinateWordVolume {σ Λ D W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [Fintype D] [Fintype W] {n₀ N : ℕ} [NeZero N] (full : Finset σ)
    (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
    (m J k d₀ : ℕ) (e : Λ ≃ D × H) (q : Fin n₀ → ℕ) (hq : ∀ i, 0 < q i)
    [∀ i, NeZero (N * q i)] (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀))
    {H₁ m₁ N₁ s₁ d U : ℕ} {Y₁ : Type} [Fintype Y₁]
    (e₁ : (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) ≃ Fin H₁ × Y₁)
    (data : Fin d ≃ sliceData H₁ m₁ N₁ s₁)
    (hu : 2 ≤ U) (hd : 0 < d₀)
    (hfull : 0 < full.card)
    (hf : 2^s₁*m₁*2*U^300 ≤ 2^s₁*(N₁/2^s₁))
    (hl : (Fintype.card Y₁:ℝ) ≤ (N₁:ℝ)^m₁*(1+1/(U:ℝ)^300))
    {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {Ξ X : Type} [Fintype X] [DecidableEq X]
    (eX : X ≃ (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)))
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m₁*s₁) × Bool → ℤ → List Ξ}
    {bits r k₂ : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k₂ d)
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(U/2))
    (hr : r ≤ Fintype.card X / (2*U^500))
    (he : (waveIndices x).card * v.q ≤ Fintype.card X / (4*U^500))
    (hc : (waveIndices x).card * v.w ≤ Fintype.card X / (4*U^500)) :
    let active := (↥full → D) × (↥full → AddChar (faceBox (fun i => N * q i)) ℂ)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let passive := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    Fintype.card v.A = Fintype.card active →
    Fintype.card v.I = Fintype.card I →
    Fintype.card v.H = Fintype.card passive →
    ∀ (β η : ℝ), 0 < d →
    ((∏ i, q i : ℕ):ℝ) / d₀ ≤ (2:ℝ)^n₀ * exp (-(η/2 * log β)) →
    (n₀:ℝ)*log 2 + log full.card + log 2 + (300:ℕ)*log U ≤ η/2 * log β →
    log d + log (Fintype.card passive) + 1 + 7*log 2 + 600*log U ≤
      (full.card:ℝ)*(η/2 * log β - n₀) →
    LetterVolume (m₁*s₁) d U (Fintype.card v.A) (Fintype.card v.I) (Fintype.card v.H) v.orbit.ρ := by
  intro active I passive ha hi hp β η hd' hbudget hsize haux
  have ht := tile_budget (b := 300) hd hfull (by omega : 0 < U) hbudget hsize
  have hrank := v.relative_rank hu hX hr he hc
  rw [Fintype.card_congr eX] at hx hX hrank
  rw [ha,hi,hp]
  exact coordinateLetterVolume full H m J k d₀ e q hq hm e₁ data hu hd ht hf hl
    hx hX β η _ hd' hbudget haux hrank

end Q484.MovingCompare
