import Q484.Smooth.GlobalPassiveBound
import Q484.Smooth.GlobalPassiveInverse
import Q484.Smooth.SimplexFree

namespace Q484.Smooth
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem globalPassiveSample {R G K Q P W I : Type} [Fintype R] [DecidableEq R]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    {N d H₁ : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : R → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (M D : R → Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (fr : W × I ≃ (R → JetIndex d J × G))
    (row : (Q × (R → JetIndex d J × G)) × P ≃ Fin H₁)
    (idx : I × ((Q × W) × P) ≃ Fin H₁) :
    let U := jointMatrix (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let V := jointMatrix (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let C := globalPassiveCore fr row idx U
    let A := (globalPassiveCore fr row idx V.transpose).transpose
    C * A = 1 ∧ A * C = 1 ∧
      (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card R) ∧
      (∀ i j, ‖A i j‖ ≤ simplexLoss d J B ^ Fintype.card R) := by
  intro U V C A
  have hs (r : R) := simplexSamplePair τ (χ r) J (M r) (D r) (q r)
    (hχ r) (hDM r) hB (hM r) (hD r) hH hr
  have huv : U * V = 1 := jointMatrix_mul _ _ (fun r => (hs r).2.1)
  obtain ⟨hca,hac⟩ := globalCore_inverse fr row idx U V huv
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine ⟨hca,hac,globalPassiveCore_bound fr row idx U (by positivity) ?_,
    globalPassiveCore_boundD fr row idx V (by unfold simplexLoss; positivity) ?_⟩
  · exact jointMatrix_bound _ (fun r => (hs r).2.2.1)
  · exact jointMatrix_bound _ (fun r => (hs r).2.2.2.1)

end Q484.Smooth
