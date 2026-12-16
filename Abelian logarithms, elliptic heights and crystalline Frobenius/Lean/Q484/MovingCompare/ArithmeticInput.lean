import Q484.MovingCompare.ShiftInput
import Q484.MovingCompare.RoundSlack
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

structure ArithmeticInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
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
  cover : DiscCover K
  hN : ∀ i, (Fintype.card (RoundState (Fintype.card (z i).A) (z i).I (z i).H) : ℝ) ≤ ((2 : ℝ)^u)
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hs : 0 < (n*l)
  packing : ∀ i, Packing (n*l) d u (Fintype.card (z i).A) (Fintype.card (z i).I) (Fintype.card (z i).H) (z i).ρ
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)

  hρ : ∀ i, ((z i).ρ : ℝ) ≤ (2 : ℝ)^u

  hkmax : ∃ height : ℝ, precision ≤ height ∧
    (u : ℝ)^400*(W+height+1) ≤ (2 : ℝ)^u ∧ (k : ℝ) ≤ (W+height+1)*(u : ℝ)^2

attribute [instance] ArithmeticInput.nz ArithmeticInput.nonempty ArithmeticInput.fx ArithmeticInput.dx
  ArithmeticInput.fy ArithmeticInput.dy ArithmeticInput.ff ArithmeticInput.df

theorem ArithmeticInput.shifts {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : ArithmeticInput event u m degree W precision) (hp0 : 0 ≤ precision)
    (hW : (u : ℝ)^400 ≤ W) (hslack : (u : ℝ)^400 * (W + precision + 1) ≤ (2 : ℝ)^u) :
    Nonempty (ShiftInput event u m degree W precision) := by
  have hu : 0 < u := by have := v.hu; omega
  have hs : v.n*v.l ≤ u := by have := v.hn; omega
  have ht : ((u^100 : ℕ) : ℝ) = (u : ℝ)^100 := by norm_cast
  obtain ⟨height,hle,hscale,hkmax⟩ := v.hkmax
  obtain ⟨prec,hprec₀,hdepth,htail,hround,hak,hp⟩ :=
    round_slack v.hu hs ht ((by positivity : 0 ≤ (u : ℝ)^400).trans hW) (hp0.trans hle) hscale hkmax
  have hprec : ((u : ℝ)+1) + precision / 3 + (W+2)*((u^100 : ℕ):ℝ) + (u : ℝ)^380 + 2 ≤ prec := by
    linarith only [hprec₀,hle]
  refine ⟨{
    t := u^100
    htime := ht
    a := 2^u
    b := u^400
    prec := prec
    hp0 := hp0
    hak := hak
    hp := hp
    hprec := hprec
    hdepth := hdepth
    htail := htail
    hbpos := by positivity
    hbw := by simpa only [Nat.cast_pow] using hW
    ha := le_rfl
    hround := hround
    N₀ := v.N₀
    Y₀ := v.Y₀
    F₀ := v.F₀
    H := v.H
    n := v.n
    l := v.l
    L := v.L
    X := v.X
    d := v.d
    τ := v.τ
    ii := v.ii
    hii := v.hii
    bits := v.bits
    e := v.e
    f := v.f
    A := v.A
    D := v.D
    bound := v.bound
    hda := v.hda
    hA := v.hA
    hD := v.hD
    x := v.x
    E := v.E
    Z := v.Z
    δ := v.δ
    B := v.B
    ρ := v.ρ
    M := v.M
    P := v.P
    r := v.r
    T := v.T
    hE := v.hE
    he := v.he
    hM := v.hM
    hsmall := v.hsmall
    hsize := v.hsize
    hshift := v.hshift
    hrd := v.hrd
    hbits := v.hbits
    hd := v.hd
    hn := v.hn
    hu := v.hu
    hm := v.hm
    hP := v.hP
    hx := v.hx
    hx' := v.hx'
    dataEquiv := v.dataEquiv
    J := v.J
    hJ := v.hJ
    hden := v.hden
    hB := v.hB
    hall := v.hall
    hδ := v.hδ
    hdl := v.hdl
    hnl := v.hnl
    hJlog := v.hJlog
    hW := v.hW
    k := v.k
    z := v.z
    cover := v.cover
    hN := v.hN
    hk := v.hk
    hs := v.hs
    packing := v.packing
    hK := v.hK
    hdisc := v.hdisc
    hρ := v.hρ
  }⟩

end
end Q484.MovingCompare


