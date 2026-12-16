import Q484.Stopping.NodeCoordinates
import Q484.Tensor.SampledNodeRank
import Q484.Stopping.NodeSize
import Q484.Smooth.SampledPhysicalFamily
import Q484.Tensor.SampledLoss
import Q484.Tensor.SampledRounding
import Q484.Tensor.SampledEpsilon
import Q484.Tensor.SampledStationCard

namespace Q484.Tensor
open Q484.Smooth Q484.Compression Q484.Stopping Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem sampledScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E) :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let J₂ := jetOrder m₂
    let L := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k
    let n := k*(3*2^k)
    let Z := ⌈(m₂:ℝ)*R^E⌉₊
    let M := 2*⌈(m₂:ℝ)*R^C⌉₊
    let P₀ := (2*U+2*M+1)*U^3
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)
    let δ := 1/(2:ℝ)^(P₀+U+2)
    ∀ [NeZero N] {H : ℕ} {I σ η W : Type}
      [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
      [Fintype W] [DecidableEq W] (S : AddSubgroup (η → ZMod N)) [Fintype S]
      (h : η → ℂ), sampledBounds h m₂ k N S → S.index = m₂ →
      Fintype.card η = b → k * Fintype.card η ≤ c →
      ∀ (full : Finset σ), full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k →
      (fullᶜ).card ≤ L → Fintype.card W ≤ m₂^(c*L) →
      ∀ (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
      (e : I ≃ Fin H × (↥full → Fin m₂ × Multiplicative S))
      (coord : Fin m₀ ↪ ↥full × η), 0 < H →
      ∀ (rr : ℕ) (B₁ δ₁ C₀ : ℝ), 1 ≤ B₁ → 0 ≤ δ₁ → 0 ≤ C₀ →
      C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) → B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C) →
      δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T) → (rr:ℝ)/Fintype.card I ≤ (R^18)⁻¹ →
      let ρ := (Fintype.card I:ℝ)/R^10
      let r := coordinateRank H m₀ N s₀ y ρ
      let X := (RetainedBox full m₂ J₂ × (↥full → Multiplicative S)) × W
      let loss := fun u : ℤ =>
          H * (Fintype.card (Fin m₀ → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m₂ × Multiplicative S) - Fintype.card (Fin m₀ → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m₂))) + k * (3 * 2^k) * rr * N
      0 < m₂ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → u.natAbs < m₂^k) ∧
      (Fintype.card I:ℝ)^n * (n+1:ℕ) * (B₁+δ₁)^n * δ₁ ≤ δ ∧
      (N:ℝ)^m₀ * Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full) ≤ 2^M ∧
      ((waveIndices y).card:ℝ) * (δ + (2/(2:ℝ)^bits)*B₀) ≤ 1/2^(P₀+1) ∧
      ((waveIndices y).card:ℝ) * (δ+B₀) ≤ 2^T₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, H*((8*(1/y)*N+4*(2:ℝ)^(waveBit t))*(N:ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r) ∧
      r ≤ 2^U ∧ P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits ∧
      Fintype.card I ≤ 2^(U/2) ∧ m₀*s₀+1 ≤ U ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
      (2*U+2*M+1)*U^3 ≤ P₀ ∧ 0 ≤ y ∧ (U:ℝ)^1203 ≤ y^3 ∧
      ((Fintype.card I:ℝ)*C₀+1)^n ≤ B₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → (loss u:ℝ) ≤ ρ*N) ∧
      r ≤ Fintype.card I / (8*U^500) ∧
      (bits:ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((3*U+2*M+2*T₀+5:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧ (waveIndices y).card ≤ 2^U := by
  have hk' : 0 < k := by omega
  filter_upwards [node_coordinates scale hk' hb (a := 1) zero_lt_one hC hT hE,
    sampledNodeRank scale hk, node_size scale hk' c, scale.m_top.eventually (eventually_gt_atTop 0)]
    with i hc₀ hr₀ hsz hm₂
  intro m₂ N U R y s₀ m₀ J₂ L n Z M P₀ T₀ bits B₀ δ nz H I σ η W _ _ _ _ _ _ _ _
  intro S _ h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁ C₀ hB₁ hδ₁ hC₀
  intro hlevel hbase hround budget ρ r X loss
  obtain ⟨hx,hx',hwave,hnk,hn,hs',_,hrad,hsplit⟩ := hc₀
  change 0 < m₀*s₀ at hs'
  have hdim : 0 < m₀ := Nat.pos_of_ne_zero (fun he => by rw [he,zero_mul] at hs'; exact lt_irrefl _ hs')
  have hspos : 0 < s₀ := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hs'; exact lt_irrefl _ hs')
  have hn₀ : m₀ = b * full.card := by rw [hf]
  have hfu : Fintype.card (↥full) ≤ U := by
    rw [Fintype.card_coe]
    exact (Nat.le_mul_of_pos_left _ hb).trans (hn₀.symm.le.trans
      ((Nat.le_mul_of_pos_right _ hspos).trans (Nat.le_of_succ_le hn)))
  obtain ⟨hM,hlev,hu₀,hm₀,hW,_,hwidth,hbits,hbase',hround'⟩ :=
    hsplit _ hfu C₀ B₁ 0 δ₁ hlevel hbase (by positivity) hround
  have hfull : full.card ≤ L := by
    rw [hf]
    exact Nat.pow_le_pow_left (Nat.le_add_left _ 1) _
  have hd := hsz full S hi idx e hκ hfull hrest hW₂
  obtain ⟨hrank,hrd,hr₁,hbudget⟩ := hr₀ S h hs e coord hH hdim hd
  obtain ⟨hm,hX,_⟩ := sampledStationCard (k := k) S full hi hη rfl e hH hm₂
  let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S)) W) idx
  obtain ⟨hu,hR₁⟩ := sampledLoss (s := s₀) full e e₀ hn₀ hm hX y rr ρ hrad (hbudget rr hX budget)
  obtain ⟨hB₀,hsmall,hsize⟩ := sampledRounding (n := n) (P := P₀) (M := M) hwave hd hC₀ hlev
  have hε₁ := sampledEpsilon (P := P₀) hd hnk hB₁ hδ₁ hbase' hround'
  exact ⟨hm₂,hu,hε₁,hM,hsmall,hsize,hrank,hrd,le_rfl,hd,hn,hu₀,hm₀,le_rfl,hx,hx',
    hB₀,hR₁,hr₁,hbits,hW,hwidth,hwave⟩

end Q484.Tensor


