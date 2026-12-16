import Q484.MovingCompare.SliceBits
import Q484.MovingCompare.PackCard
import Q484.MovingCompare.ArithmeticInput
import Q484.MovingCompare.JetShiftWord
import Q484.MovingCompare.WordSize
import Q484.MovingCompare.WordMain
namespace Q484.MovingCompare

structure LetterVolume (s d u A I H ρ : ℕ) : Prop where
  ha : 0 < A
  hi : 0 < I
  hh : 0 < H
  vol : (A : ℝ)*I*H ≤ 2^s*d*(1+1/(u : ℝ)^200)
  gain : 7 * Real.log 2 + 600 * Real.log u ≤ (s : ℝ)*Real.log 2 - Real.log A - 2*Real.log H
  rank : (ρ : ℝ) ≤ (A : ℝ)*I*H*((u : ℝ)^500)⁻¹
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

structure LetterInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  H : ℕ
  n : ℕ
  l : ℕ
  N₀ : ℕ
  [nz : NeZero N₀]
  [nonempty : Nonempty (sliceData H n N₀ l)]
  X : Type
  J₀ : ℕ
  Λ : Type
  F₀ : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [fy : Fintype Λ]
  [dy : DecidableEq Λ]
  [ff : Fintype F₀]
  [df : DecidableEq F₀]
  d : ℕ
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  bits : ℕ
  e : X ≃ Fin H × (Fin J₀ × Λ)
  f : (Fin n → Fin N₀) ↪ F₀
  A : Matrix (Fin J₀ × Λ) F₀ ℂ
  D : Matrix F₀ (Fin J₀ × Λ) ℂ
  bound : ℝ
  hda : D * A = 1
  hA : ∀ i j, ‖A i j‖ ≤ bound
  hD : ∀ i j, ‖D i j‖ ≤ bound
  x : ℝ
  Ξ : Type
  Z : Ξ → Matrix X X K
  digits : Fin (n*l) × Bool → ℤ → List Ξ
  δ : ℝ
  B : ℝ
  ρ : ℝ
  M : ℕ
  P : ℕ
  r : ℕ
  T : ℕ
  main : WordMain (n := n) (l := l) τ e f A D x Z digits δ ρ
  hM : (N₀ : ℝ)^n * bound ≤ 2^M
  hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1)
  hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T
  hshift : ∀ a : Fin (n*l) × Bool,
    H * ((8 * (1/x) * N₀ + 4 * (2 : ℝ)^(waveBit a)) * (N₀ : ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ r
  hrd : r ≤ 2^u
  hbits : P+u+(2*u+2*M+T+1)+4 ≤ bits
  hd : Fintype.card X ≤ 2^(u/2)
  hu : 1024 ≤ u
  hm : u^400 ≤ 2*u+2*M+1
  hP : (2*u+2*M+1)*u^3 ≤ P
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  dataEquiv : Fin d ≃ sliceData H n N₀ l
  sizes : WordSize (n := n) (l := l) x Z digits W B
  hδ : 0 ≤ δ
  hW : ((u+u*(n*l+1)+(bits+2)*2+(bits*2+5)*(n*l)+1 : ℕ) : ℝ) ≤ W
  k : ℕ
  z : ∀ i : ↥(badSet event), ShiftWord (m := n) (s := l) τ i.val x Z digits bits r B
    ((r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*u+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (2^M + 2 / (2 : ℝ)^bits) precision k d
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hs : 0 < (n*l)
  volume : ∀ i, LetterVolume (n*l) d u (Fintype.card (z i).A) (Fintype.card (z i).I) (Fintype.card (z i).H) (z i).orbit.ρ
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)


  hkmax : ∃ height : ℝ, precision ≤ height ∧
    (u : ℝ)^400*(W+height+1) ≤ (2 : ℝ)^u ∧ (k : ℝ) ≤ (W+height+1)*(u : ℝ)^2

attribute [instance] LetterInput.nz LetterInput.nonempty LetterInput.fx LetterInput.dx
  LetterInput.fy LetterInput.dy LetterInput.ff LetterInput.df


theorem LetterInput.arithmetic {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : LetterInput event u m degree W precision) (cover : DiscCover K) :
    Nonempty (ArithmeticInput event u m degree W precision) := by
  obtain ⟨E,hE,he⟩ := v.main.model v.hda
  obtain ⟨J,hJ,hden,hall,hJlog⟩ := v.sizes.bounds
  have hd : 0 < v.d := by
    let a := v.dataEquiv.symm (Classical.choice (inferInstance : Nonempty (sliceData v.H v.n v.N₀ v.l)))
    exact lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  obtain ⟨hn,hdl,hnl⟩ := slice_bits v.e v.f v.A v.D v.hda v.dataEquiv hd
    (by have := v.hu; omega : 2 ≤ u) v.hd
  have cards (i : ↥(badSet event)) :=
    pack_card (v.volume i).ha (v.volume i).hi (v.volume i).hh hd
      (by have := v.hu; omega : 2 ≤ u) hdl hnl (v.volume i).vol (v.volume i).gain (v.volume i).rank
  refine ⟨{
    Y₀ := Fin v.J₀ × v.Λ
    Z := fun t j => ((v.digits t j).map v.Z).prod
    E := E
    hE := hE
    he := he
    J := J
    hJ := hJ
    hden := hden
    hall := hall
    hJlog := hJlog
    z := fun i => (v.z i).orbit
    H := v.H
    n := v.n
    l := v.l
    L := u/2-v.n*v.l
    N₀ := v.N₀
    X := v.X
    F₀ := v.F₀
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
    δ := v.δ
    B := v.B
    ρ := v.ρ
    M := v.M
    P := v.P
    r := v.r
    T := v.T
    hM := v.hM
    hsmall := v.hsmall
    hsize := v.hsize
    hshift := v.hshift
    hrd := v.hrd
    hbits := v.hbits
    hd := v.hd
    hn := hn
    hu := v.hu
    hm := v.hm
    hP := v.hP
    hx := v.hx
    hx' := v.hx'
    dataEquiv := v.dataEquiv
    hB := v.sizes.nonneg
    hδ := v.hδ
    hdl := hdl
    hnl := hnl
    hW := v.hW
    k := v.k
    cover := cover
    hN := fun i => by
      simp only [RoundState,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]
      exact (cards i).2.1
    hk := v.hk
    hs := v.hs
    packing := fun i => ⟨(v.volume i).ha,(v.volume i).hi,(v.volume i).hh,hn,(cards i).1,
      (v.volume i).vol,(v.volume i).gain,(v.volume i).rank⟩
    hK := v.hK
    hdisc := v.hdisc
    hρ := fun i => (cards i).2.2.1
    hkmax := v.hkmax
  }⟩

end
end Q484.MovingCompare




