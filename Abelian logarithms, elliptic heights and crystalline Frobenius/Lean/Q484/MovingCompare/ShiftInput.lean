import Q484.MovingCompare.BudgetInput
import Q484.MovingCompare.JetShiftOrbit
import Q484.MovingCompare.WholeGrid
import Q484.MovingCompare.RoundSize
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth Q484.Compression
open Real NumberField
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

structure ShiftInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  H : ℕ
  n : ℕ
  l : ℕ
  L : ℕ
  N₀ : ℕ
  [nz : NeZero N₀]
  [nonempty : Nonempty (sliceData H n N₀ l)]
  X : Type
  Y₀ : Type
  F₀ : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [fy : Fintype Y₀]
  [dy : DecidableEq Y₀]
  [ff : Fintype F₀]
  [df : DecidableEq F₀]
  d : ℕ
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  bits : ℕ
  e : X ≃ Fin H × Y₀
  f : (Fin n → Fin N₀) ↪ F₀
  A : Matrix Y₀ F₀ ℂ
  D : Matrix F₀ Y₀ ℂ
  bound : ℝ
  hda : D * A = 1
  hA : ∀ i j, ‖A i j‖ ≤ bound
  hD : ∀ i j, ‖D i j‖ ≤ bound
  x : ℝ
  E : Fin (n*l) × Bool → ℤ → Matrix X X ℂ
  Z : Fin (n*l) × Bool → ℤ → Matrix X X K
  δ : ℝ
  B : ℝ
  ρ : ℝ
  M : ℕ
  P : ℕ
  r : ℕ
  T : ℕ
  hE : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ((distinguishedLift e (fullWaveTerm f A D a j) - E a j).rank : ℝ) ≤ ρ
  he : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ i k, ‖E a j i k - τ (Z a j i k)‖ ≤ δ
  hM : (N₀ : ℝ)^n * bound ≤ 2^M
  hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1)
  hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T
  hshift : ∀ a : Fin (n*l) × Bool,
    H * ((8 * (1/x) * N₀ + 4 * (2 : ℝ)^(waveBit a)) * (N₀ : ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ r
  hrd : r ≤ 2^u
  hbits : P+u+(2*u+2*M+T+1)+4 ≤ bits
  hd : Fintype.card X ≤ 2^(u/2)
  hn : n*l+1 ≤ u
  hu : 1024 ≤ u
  hm : u^400 ≤ 2*u+2*M+1
  hP : (2*u+2*M+1)*u^3 ≤ P
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  dataEquiv : Fin d ≃ sliceData H n N₀ l
  J : Ideal (𝓞 K)
  hJ : J ≠ ⊥
  hden : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ i k, IdealClears J (Z a j i k)
  hB : 0 ≤ B
  hall : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ (σ : K →+* ℂ) i k, ‖σ (Z a j i k)‖ ≤ B
  hδ : 0 ≤ δ
  hdl : d ≤ 2^L
  hnl : 3*(n*l)+2*L ≤ 2*u
  hJlog : normalizedLogNorm J ≤ W * Real.log 2
  hW : ((u+u*(n*l+1)+(bits+2)*2+(bits*2+5)*(n*l)+1 : ℕ) : ℝ) ≤ W
  k : ℕ
  z : ∀ i : ↥(badSet event), ShiftOrbit (m := n) (s := l) τ i.val x Z bits r B
    ((r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*u+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (2^M + 2 / (2 : ℝ)^bits) precision k d
  t : ℕ
  htime : (t : ℝ) = (u : ℝ)^100
  cover : DiscCover K
  a : ℕ
  b : ℕ
  prec : ℝ
  hp0 : 0 ≤ precision
  hN : ∀ i, (Fintype.card (RoundState (Fintype.card (z i).A) (z i).I (z i).H) : ℝ) ≤ ((2 : ℝ)^u)
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hp : 0 ≤ prec
  hprec : ((u : ℝ)+1) + precision / 3 + (W+2)*t + (u : ℝ)^380 + 2 ≤ prec
  hdepth : ((u : ℝ)+1) + (W+1)*t + (u : ℝ)^380 + 2 ≤ a
  htail : (u : ℝ)*t + ((u : ℝ)+1) + ((u : ℝ)+2) + (4*(u : ℝ)+6)*(((n*l)+2 : ℕ) : ℝ)*t + (u : ℝ)^380 + 1 ≤ b
  hs : 0 < (n*l)
  packing : ∀ i, Packing (n*l) d u (Fintype.card (z i).A) (Fintype.card (z i).I) (Fintype.card (z i).H) (z i).ρ
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  ha : a ≤ 2^u

  hρ : ∀ i, ((z i).ρ : ℝ) ≤ (2 : ℝ)^u
  hround : prec + ((3*u + (u+1) + (u+k+1)*((n*l)+1) + (2*u+k+2) : ℕ) : ℝ) ≤ a

attribute [instance] ShiftInput.nz ShiftInput.nonempty ShiftInput.fx ShiftInput.dx
  ShiftInput.fy ShiftInput.dy ShiftInput.ff ShiftInput.df

theorem ShiftInput.budget {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : ShiftInput event u m degree W precision) : Nonempty (BudgetInput event u m degree W precision) := by
  obtain ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',terms,eq,cost,len,err,hbase,grid⟩ :=
    wholeFull_grid v.τ (algebraMap F K v.ii) v.hii v.bits v.e v.f v.A v.D v.hda v.hA v.hD
      v.x v.E v.Z v.hE v.he v.hM v.hsmall v.hsize v.hshift v.hrd v.hbits v.hd v.hn v.hu
      v.hm v.hP v.hx v.hx' (reverseBitsEquiv (v.n*v.l)) v.dataEquiv v.J v.hJ v.hden v.hB v.hall
      v.hδ v.hdl v.hnl v.hJlog v.hW
  let index := gridEnd (reverseBitsEquiv (v.n*v.l)) v.dataEquiv
  let z := fun i => (v.z i).digits j hj terms corr (out.submatrix index id) (input.submatrix id index)
    len hr v.hall hT (fun σ a b => ho' σ (index a) b) (fun σ a b => hi' σ a (index b)) cost v.hs
  obtain ⟨hcost,hY,hZ⟩ := round_size v.hak v.ha (le_refl ((2 : ℝ)^u))
  have hl : v.L ≤ u := by have := v.hnl; omega
  refine ⟨{
    s := v.n*v.l
    d := v.d
    τ := v.τ
    ii := v.ii
    hii := v.hii
    base := _
    grid := Classical.choice grid
    k := v.k
    amp := (W+2)*v.t
    C := (2 : ℝ)^(3*u+6)
    N := (2 : ℝ)^u
    z := z
    hh := round_amp v.t (v.hbpos.le.trans v.hbw)
    hC := by positivity
    hcost := fun i => hcost _ (v.hρ i)
    Y := (u : ℝ)+2
    Z := 4*(u : ℝ)+6
    hn := by positivity
    hY := hY
    hZ := hZ
    hu := by exact_mod_cast (show 40 ≤ u by have := v.hu; omega)
    hsize := by exact_mod_cast (show v.n*v.l ≤ u by have := v.hn; omega)
    hd2 := v.hdl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    hNu := le_rfl
    t := v.t
    htime := v.htime
    cover := v.cover
    a := v.a
    b := v.b
    prec := v.prec
    hp0 := v.hp0
    hN := v.hN
    hak := v.hak
    hk := v.hk
    hp := v.hp
    hprec := v.hprec
    hdepth := v.hdepth
    htail := v.htail
    hs := v.hs
    packing := v.packing
    hbpos := v.hbpos
    hbw := v.hbw
    hK := v.hK
    hdisc := v.hdisc
    ha := v.ha
    hρ := v.hρ
    hround := v.hround
  }⟩

end
end Q484.MovingCompare


