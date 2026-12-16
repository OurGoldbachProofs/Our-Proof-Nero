import Q484.Stopping.NodeJetCard
import Q484.Upper.ProperSelectionCard
import Q484.Scales.Absorption

namespace Q484.Stopping
open Q484.Upper Q484.Compression Q484.Smooth Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem node_jet_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k d c : ℕ} (γ : Type) [Fintype γ] (hk : 2 ≤ k)
    (hc : k*(Fintype.card γ+1)^k + (2*d)*k + k*k*Fintype.card γ ≤ c) :
    ∀ᶠ j in atTop, let B := ⌈(X (m j))^3⌉₊
      let N := (m j)^k
      let P := ↥((fullSelectionIndices (Fin k) (Fin B × γ))ᶜ)
      ∀ [NeZero N] {W₂ W₃ : Type} [Fintype W₂] [Fintype W₃],
      Fintype.card W₃ = Fintype.card ((P → ZMod N) ×
        (Fin k × Fin B → JetIndex d (jetOrder (m j)))) →
      Fintype.card W₃ * N^(k*(B*Fintype.card γ)) = Fintype.card W₂ * N^k →
      Fintype.card P ≤ c*((1+B)^k-B^k) ∧
      Fintype.card W₂ ≤ (m j)^(c*((1+B)^k-B^k)) := by
  filter_upwards [h.precision_square 0 ((40:ℕ):ℝ),
    h.m_top.eventually (eventually_gt_atTop 0)] with j hj hm
  intro B N P nz W₂ W₃ _ _ h₃ hcard
  have hJ : jetOrder (m j) ≤ m j ^ 2 := by
    apply Nat.ceil_le.mpr
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,Nat.cast_pow] using hj
  have hp : Fintype.card P ≤ (Fintype.card γ+1)^k*((1+B)^k-B^k) := by
    simpa only [P, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] using
      properSelectionCard (Fin k) (Fin B) γ
  have hA : (Fintype.card γ+1)^k ≤ c := by
    have ha := Nat.le_mul_of_pos_left ((Fintype.card γ+1)^k) (show 0 < k by omega)
    omega
  exact ⟨hp.trans (Nat.mul_le_mul_right _ hA),
    node_jet_card (P:=P) (B:=B) (W₂:=W₂) (W₃:=W₃) hk hm hJ hc hp h₃ hcard⟩

end Q484.Stopping
