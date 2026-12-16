import Q484.MovingCompare.JetShift
import Q484.MovingCompare.CostJet

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

structure ShiftOrbit (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (x : ℝ) (Z : Fin (m*s) × Bool → ℤ → Matrix X X K)
    (bits r : ℕ) (B₀ T R₀ precision : ℝ) (k d : ℕ) where
  A : Type
  I : Type
  H : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finH : Fintype H]
  [decH : DecidableEq H]
  core : Fin (m*s) × Bool → ℤ → Matrix X X ℂ
  model : Fin (m*s) × Bool → ℤ → Matrix X X ℂ
  i : Matrix ((H × A) × I) X ℂ
  p : Matrix X ((H × A) × I) ℂ
  hip : p * i = 1
  M : Fin (m*s) × Bool → ℤ → A → Matrix H H ℂ
  q : ℕ
  w : ℕ
  B : ℝ
  α : ℝ
  δ : ℝ
  R : ℝ
  P : ℝ
  C : ℝ
  loss : ℝ
  U : ℝ
  V : ℝ
  E : ℝ
  hEndpoint : R₀ ≤ R
  blockSize : ℝ
  blockCost : ℝ
  hSize : 1 ≤ blockSize
  hBlock : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
    ∀ a j l, ‖M t z a j l‖ ≤ blockSize
  hBlockCost : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
    ((Fintype.card H : ℝ) * 2 * blockSize)) ≤ blockCost
  hNonneg : 0 ≤ blockCost
  hE : blockCost * blockSize ≤ E
  hmodel : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (model t z - core t z).rank ≤ q
  he : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j l, ‖model t z j l - orbitEmbedding τ g (Z t z j l)‖ ≤ α
  hcore : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j l, ‖core t z j l‖ + α ≤ B
  hgrid : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (i * core t z * p - repeatedBlock I (Matrix.blockDiagonal (M t z))).rank ≤ w
  hnorm : 1 ≤ B
  hα : 0 ≤ α
  hB : 1 ≤ B₀ + δ
  hd : 0 ≤ δ
  hp : 0 ≤ P
  hc : 0 ≤ C
  small : (Fintype.card X : ℝ) * 2 * B * α ≤ δ
  hP : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card X : ℝ) * 2 * (B₀ + δ))) ≤ P
  hR : P * (B₀ + δ) + T ≤ R
  hw : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * P ≤ C
  hcost : (Fintype.card (Entry (m*s) d) : ℝ) * C ≤ (2 : ℝ)^loss
  hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)
  hU : ∀ x y, ‖i x y‖ ≤ U
  hV : ∀ x y, ‖p x y‖ ≤ V
  pos : 0 ≤ (Fintype.card X : ℝ)^2 * U * R * V + E
  hLeft : (Fintype.card X : ℝ) * (R * V) ≤ 2^k
  hRight : (Fintype.card X : ℝ) * (U * R) ≤ 2^k
  hMain : E ≤ 2^k
  hFull : E + ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k
  hFactor : (Fintype.card (RoundState (Fintype.card A) I H) : ℝ) *
      ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k

attribute [instance] ShiftOrbit.finA ShiftOrbit.decA ShiftOrbit.finI ShiftOrbit.decI
  ShiftOrbit.neI ShiftOrbit.finH ShiftOrbit.decH

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Fin (m*s) × Bool → ℤ → Matrix X X K}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftOrbit τ g x Z bits r B₀ T R₀ precision k d)

def ShiftOrbit.ρ := r + (waveIndices x).card * (v.q + v.w)

def ShiftOrbit.digits (v : ShiftOrbit τ g x Z bits r B₀ T R₀ precision k d)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (terms : Fin (m*s) × Bool → List (K × List (ShiftLetter m s x)))
    (corr : Fin (m*s) × Bool → Matrix X X K)
    (out : Matrix (ChainEnd (m*s) d) X K) (input : Matrix X (ChainEnd (m*s) d) K)
    (hlen : ∀ a, (terms a).length = (waveIndices x).card ∧ ∀ c ∈ terms a, c.2.length = 1)
    (hr : ∀ a (σ : K →+* ℂ), ((corr a).map σ).rank ≤ r)
    (hall : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (σ : K →+* ℂ) j k, ‖σ (Z t z j k)‖ ≤ B₀)
    (hT : ∀ a (σ : K →+* ℂ) j k, ‖σ (corr a j k)‖ ≤ T)
    (ho : ∀ σ : K →+* ℂ, ∀ j k, ‖σ (out j k)‖ ≤ R₀)
    (hi : ∀ σ : K →+* ℂ, ∀ j k, ‖σ (input j k)‖ ≤ R₀)
    (hs : ∀ (σ : K →+* ℂ) (n : ℕ) (b : ℝ), 0 ≤ b → ∀ a,
      stationCost n b ((terms a).map fun c => (σ c.1, c.2)) ≤
        ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((n : ℝ) * 2 * b)))
    (hms : 0 < m*s) :
    JetDigits τ g (fieldArray (fun l : ShiftLetter m s x => Z l.1 (u l.1 l.2))
      terms corr (word ∘ reverseBitsEquiv (m*s)) out input) precision k :=
  jetShift τ g x Z u hu terms corr out input hlen hms hr hall hT
    (fun σ j l => (ho σ j l).trans v.hEndpoint)
    (fun σ j l => (hi σ j l).trans v.hEndpoint) hs
    v.core v.model v.i v.p v.hip v.M v.hmodel v.he v.hcore v.hgrid
    v.hnorm v.hα v.hB v.hd v.hp v.hc v.small v.hP v.hR v.hw v.hcost v.hprec
    v.hU v.hV
    (jetBound (I := v.I) (orbitEmbedding τ g).toRingHom terms
      (fun l => v.M l.1 (u l.1 l.2)) v.hSize
      (fun l => v.hBlock _ _ (hu l.1 l.2 l.2.property))
      (fun a => (hs (orbitEmbedding τ g).toRingHom _ _ (zero_le_one.trans v.hSize) a).trans
        v.hBlockCost) v.hNonneg v.hE)
    v.pos v.hLeft v.hRight v.hMain v.hFull v.hFactor

end
end Q484.MovingCompare

