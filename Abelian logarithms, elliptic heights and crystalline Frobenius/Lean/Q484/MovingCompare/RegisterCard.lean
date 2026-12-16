import Q484.Tensor.CoordinateGain
import Q484.MovingCompare.PassiveGrowth
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Scales
open scoped Classical
set_option maxHeartbeats 2400000

private theorem jet_count (d J : ℕ) (hJ : 0 < J) :
    Fintype.card (JetIndex d J) = Nat.choose (J-1+d) d := by
  rw [← jetIndices_card_eq]
  cases d with
  | zero => simp [jetIndices,hJ.ne']
  | succ d =>
    rw [jetIndices_card _ _ (Nat.succ_pos _)]
    congr 1
    omega

theorem register_card {σ Λ : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ]
    (full : Finset σ) {m d k b : ℕ} (hm : 0 < m)
    (hl : m * Fintype.card Λ = (m^k)^b)
    (hf : full.card = (⌈(X m)^3⌉₊)^k)
    (hp : (fullᶜ).card = (1+d*⌈(X m)^3⌉₊)^k - (d*⌈(X m)^3⌉₊)^k) :
    let L := ⌈(X m)^3⌉₊
    let J' := ⌈(m:ℝ)*smoothR m^20⌉₊
    let W := Fin (k*L) → ((Fin d → Fin (m^k)) × JetIndex d (jetOrder m))
    let Y := JetIndex (fullᶜ).card J' × (W × (Fin (fullᶜ).card → Fin (m^k)))
    let X₀ := ((RetainedBox full m J' × (↥full → Λ)) × W) × (Fin (fullᶜ).card → Fin (m^k))
    Fintype.card Y = passiveSize m d k ∧
    Fintype.card X₀ = passiveSize m d k * (m^k)^(b*L^k) := by
  intro L J' W Y X₀
  have hR := smoothR_pos m
  have hJ : 0 < jetOrder m := Nat.ceil_pos.mpr (by positivity)
  have hJ' : 0 < J' := Nat.ceil_pos.mpr (by positivity)
  have hy : Fintype.card Y = passiveSize m d k := by
    simp only [Y,W,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      jet_count _ _ hJ, jet_count _ _ hJ',hp,passiveSize,L,J']
    ring
  refine ⟨hy,?_⟩
  rw [← hy]
  simp only [X₀,Y,Fintype.card_prod,Fintype.card_congr (retainedBoxEquiv full m J'),
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  change full.card = L^k at hf
  rw [← hf, pow_mul (m^k) b,← hl,mul_pow]
  ring

end Q484.MovingCompare

