import Q484.MovingCompare.StreamInput
import Q484.MovingCompare.OrbitChoices
import Q484.MovingCompare.OrbitRoundLoss
import Q484.MovingCompare.OrbitRealize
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

structure OrbitStream (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W R precision : ℝ) where
  H : ℕ
  n : ℕ
  l : ℕ
  N₀ : ℕ
  [nz : NeZero N₀]
  [nonempty : Nonempty (sliceData H n N₀ l)]
  X : Type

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
  e : X ≃ Fin H × Λ
  f : (Fin n → Fin N₀) ↪ F₀
  A : Matrix Λ F₀ ℂ
  D : Matrix F₀ Λ ℂ
  bound : ℝ
  hda : D * A = 1
  hA : ∀ i j, ‖A i j‖ ≤ bound
  hD : ∀ i j, ‖D i j‖ ≤ bound
  x : ℝ
  Ξ : Type
  Z : Ξ → Matrix X X K
  digits : Fin (n*l) × Bool → ℤ → List Ξ
  δ : ℝ
  ρ : ℝ
  M : ℕ
  P : ℕ
  r : ℕ
  E : Fin (n*l) × Bool → ℤ → Matrix X X ℂ
  hE : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ((distinguishedLift e (fullWaveTerm f A D a j) - E a j).rank : ℝ) ≤ ρ
  he : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ i k, ‖E a j i k - τ (((digits a j).map Z).prod i k)‖ ≤ δ
  hM : (N₀ : ℝ)^n * bound ≤ 2^M
  hshift : ∀ a : Fin (n*l) × Bool,
    H * ((8 * (1/x) * N₀ + 4 * (2 : ℝ)^(waveBit a)) * (N₀ : ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ r
  hrd : r ≤ 2^u
  hd : Fintype.card X ≤ 2^(u/2)
  hu : 1024 ≤ u
  hm : u^400 ≤ 2*u+2*M+1
  hP : (2*u+2*M+1)*u^3 ≤ P
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  dataEquiv : Fin d ≃ sliceData H n N₀ l
  sizes : WordSize (n := n) (l := l) x Z digits W ((2:ℝ)^W)
  hδ : 0 ≤ δ
  hs : 0 < n*l
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  hW : (u:ℝ)+2 ≤ W
  hR : 128*(u:ℝ) ≤ R
  hprec : 200*(u:ℝ)*(W*R) ≤ precision
  hMW : (M:ℝ) ≤ W
  hPW : (P:ℝ) ≤ W
  hε : δ ≤ 1 / (2:ℝ)^(P+u+2)
  hwave : (waveIndices x).card ≤ 2^u
  cap : ↥(badSet event) → ℕ
  v : ∀ i : ↥(badSet event), OrbitLetters (m := n) (s := l) τ i.val x Z digits
  height : ℝ
  hle : precision ≤ height
  hscale : (u : ℝ)^400*(W*R+height+1) ≤ (2 : ℝ)^u
  hU₀ : ∀ i, 0 ≤ (v i).U
  hU : ∀ i, (v i).U ≤ 2^(height/3)
  hV₀ : ∀ i, 0 ≤ (v i).V
  hV : ∀ i, (v i).V ≤ 2^(height/3)
  hM₀ : ∀ i, 0 ≤ (v i).matrixSize
  hmatrix : ∀ i, (v i).matrixSize ≤ 2^W
  hsize : ∀ i, (v i).digitSize ≤ 2^W
  herr : ∀ i, (v i).digitError ≤ 2^(-(7/4:ℝ)*precision)
  hlen : ∀ t z, (digits t z).length ≤ u
  hrank : ∀ i t z, ((digits t z).map fun a => ((v i).error a).rank).sum ≤ cap i ∧
      (if (digits t z).isEmpty then Fintype.card (((v i).H × (v i).A) × (v i).I) - Fintype.card X else 0) +
        ((digits t z).map (v i).cost).sum ≤ cap i
  volume : ∀ i, LetterVolume (n*l) d u (Fintype.card (v i).A) (Fintype.card (v i).I)
    (Fintype.card (v i).H) (r + (waveIndices x).card * (cap i + cap i))

attribute [instance] OrbitStream.nz OrbitStream.nonempty OrbitStream.fx OrbitStream.dx
  OrbitStream.fy OrbitStream.dy OrbitStream.ff OrbitStream.df

theorem OrbitStream.stream {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W R precision : ℝ}
    (p : OrbitStream event u m degree W R precision) :
    Nonempty (StreamInput event u m degree (W*R) precision) := by
  have hu : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by have := p.hu; omega)
  have hW := p.hW
  have hR := p.hR
  have hW' : 1 ≤ W := by linarith
  have hR' : 32 ≤ R := by linarith
  have hp : 0 ≤ precision := (show 0 ≤ 200*(u:ℝ)*(W*R) by positivity).trans p.hprec
  have hd : 0 < p.d := by
    let a := p.dataEquiv.symm (Classical.choice (inferInstance : Nonempty (sliceData p.H p.n p.N₀ p.l)))
    exact lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  obtain ⟨hn,hdl,hnl⟩ := slice_bits p.e p.f p.A p.D p.hda p.dataEquiv hd
    (by have := p.hu; omega : 2 ≤ u) p.hd
  let T := ⌈W⌉₊+u+1
  let bits := p.P+u+(2*u+2*p.M+T+1)+4
  obtain ⟨ht,hsize,hsmall,hw,hcost,hk,hk₀,hk'⟩ :=
    orbit_choices hu hW hR hn p.hMW p.hPW (hp.trans p.hle) p.hwave p.hδ p.hε
  obtain ⟨hB,hB',hT,hEnd⟩ :=
    orbit_round_loss (bits := bits) p.hrd (by linarith : (u:ℝ) ≤ W) p.hMW ht hW' hR'
  have hdim (a : ℕ) (ha : a ≤ 2^u) : (a:ℝ) ≤ (2:ℝ)^W := by
    refine (show (a:ℝ) ≤ (2:ℝ)^u by exact_mod_cast ha).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have cards (i : ↥(badSet event)) :=
    pack_card (p.volume i).ha (p.volume i).hi (p.volume i).hh hd
      (by have := p.hu; omega : 2 ≤ u) hdl hnl (p.volume i).vol (p.volume i).gain (p.volume i).rank
  have hstate (i : ↥(badSet event)) :
      (Fintype.card (RoundState (Fintype.card (p.v i).A) (p.v i).I (p.v i).H):ℝ) ≤ 2^W := by
    simp only [RoundState,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]
    exact hdim _ (by exact_mod_cast (cards i).2.1)
  have hh (i : ↥(badSet event)) : (Fintype.card (p.v i).H:ℝ) ≤ 2^W := by
    apply hdim
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (p.volume i).ha (p.volume i).hi)).trans
      (by exact_mod_cast (cards i).2.1)
  have hentry : (Fintype.card (Entry (p.n*p.l) p.d):ℝ) ≤ 2^(W*R) := by
    have ht := (Real.sqrt_le_iff.mp (shifted_count hdl hnl)).2
    refine ht.trans ?_
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ W by linarith) (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have z (i : ↥(badSet event)) :=
    (p.v i).realize (r := p.r) (bits := bits)
      (one_le_mul_of_one_le_of_one_le hW' (by linarith : 1 ≤ R)) hu hn p.hprec p.hle hk hB hB' hT hEnd
      ((hdim _ (p.hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))).trans hB')
      hentry ((hdim _ p.hwave).trans hB') ((hh i).trans hB')
      ((hstate i).trans hB') (p.hU₀ i) (p.hU i) (p.hV₀ i) (p.hV i)
      (p.hM₀ i) ((p.hmatrix i).trans hB') ((p.hsize i).trans hB') (p.herr i) p.hlen (p.hrank i)
  let w := fun i => (z i).choose
  have vol (i) : LetterVolume (p.n*p.l) p.d u (Fintype.card (w i).A) (Fintype.card (w i).I)
      (Fintype.card (w i).H) (w i).orbit.ρ := by
    obtain ⟨ha,hi,hh,hq,hc⟩ := (z i).choose_spec
    rw [ShiftWord.orbit_ρ,ShiftWord.ρ]
    unfold w
    rw [ha,hi,hh,hq,hc]
    exact p.volume i
  exact ⟨{ p with
    bits := bits
    B := (2:ℝ)^W
    T := T
    hsmall := hsmall
    hsize := hsize
    hbits := le_rfl
    sizes := p.sizes.enlarge hw
    hW := hcost
    k := ⌈p.height⌉₊
    z := w
    hk := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (div_le_div_of_nonneg_right p.hle (by norm_num : (0:ℝ) ≤ 3))).trans hk₀
    volume := vol
    hkmax := ⟨p.height,p.hle,p.hscale,hk'⟩ }⟩

end
end Q484.MovingCompare

