import Q484.JointCrystal.CurveWindowTrace
import Q484.Criterion.BuildTrace
import Q484.Criterion.RawApprox
import Q484.Criterion.StreamApprox
import Q484.Spectral.Identity

namespace Q484.JointCrystal
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Residues.relabel {receiving : Prop} {F J J' : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}
    (B : Residues receiving F J q R) (f : J' → J) : Residues receiving F J' q R where
  L := B.L
  s := B.s
  samples := B.samples
  ξ := B.ξ
  A := B.A ∘ f
  lift := B.lift
  T := fun v i => B.T v i ∘ f
  c := B.c
  D := B.D
  hden := fun m hm v hv i hi d hd j => B.hden m hm v hv i hi d hd (f j)
  hzero := B.hzero
  hcong := B.hcong
  hres := fun h m hs hm j => B.hres h m hs hm (f j)
  hξ := B.hξ
  hA := fun m hm hs j => B.hA m hm hs (f j)

set_option maxHeartbeats 2200000 in
theorem curve_window_selected {receiving : Prop}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E)
    {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : Residues receiving F (StationStreams bits width copies) q R)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → StationStreams bits width copies → F)
    (hX : rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
    (support : (ChainEntries bits width copies) → Finset ℤ) (coeff : (ChainEntries bits width copies) → ℤ → ℤ)
    (rounded : (ChainEntries bits width copies) → ℝ) (hround : rounded = fun i => dyadicTrunc (support i) (coeff i) m)
    (P : ((ChainEntries bits width copies) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower bits width copies) P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : P (identityPower bits width copies) = (copies : ℝ) * ideal)
    (models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      Nonempty (ModelData (ChainEntries bits width copies) rounded (P rounded) ((copies : ℝ) * ∑ i ∈ s, cost i) overhead))
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → L → ℝ)
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) - rawVector ξ original‖ ≤ a₀)
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ places, ∑ i, model v i) - traceVector (rounded ∘ streamEntries bits width copies)‖ ≤ b₀)
    (herr : a₀ + (∑ v ∈ places, ∑ i, err v i) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  let j : ChainEntries bits width copies := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hj := (identityPower_slice bits width copies j).mpr (fun _ => ⟨rfl,rfl,rfl⟩)
  subst rounded
  refine ⟨{
    F := F
    J := ChainEntries bits width copies
    A := A
    Y := identityPower bits width copies
    j := j
    hj := hj
    hy := identityPower_frob bits width copies hd
    q := q
    hm := hm
    hq := hq
    R := R
    frac := frac
    localInput := B.relabel (streamEntries bits width copies).symm
    support := support
    digits := coeff
    P := P
    diam := diam
    delta := delta
    cmp := cmp
    s := s
    cost := cost
    u := u
    len := len
    C := C
    H := H
    γ := γ
    ε := ε
    scale := scale
    data := data
    ideal := ideal
    δ := δ
    hstep := hstep
    hu := hu
    hlen := hlen
    hγ := hγ
    hdim := hdim
    hgap := hgap
    hideal := hideal
    hslack := hslack
    t := copies
    overhead := overhead
    tol := tol
    Dhalf := Dhalf
    ht := Nat.cast_nonneg copies
    hD := hD
    hq' := hq'
    hY := hY
    models := models
    herr := ?_
    htol := htol
    hsmall := hsmall
    size := size
    small := small
    budget := budget }⟩
  rw [← frob_relabel (streamEntries bits width copies)]
  have eq : (identityPower bits width copies - (fun i => dyadicTrunc (support i) (coeff i) m) - fun j =>
      (Algebra.trace ℚ F (rawTraceArray B.s B.samples B.ξ (B.A ∘ (streamEntries bits width copies).symm) B.lift (fun v i => B.T v i ∘ (streamEntries bits width copies).symm) j) : ℝ)) ∘ streamEntries bits width copies =
      (identityPower bits width copies ∘ streamEntries bits width copies) -
      ((fun i => dyadicTrunc (support i) (coeff i) m) ∘ streamEntries bits width copies) - fun j =>
        (Algebra.trace ℚ F (rawTraceArray B.s B.samples B.ξ B.A B.lift B.T j) : ℝ) := by
    funext j
    simp [rawTraceArray]
  dsimp only [Residues.relabel]
  rw [eq, hX]
  exact rawApprox places (fun _ => Finset.univ) ξ original lift T _ _ model err ha
    (fun v hv i _ => he v hv i) hb herr

end Q484.JointCrystal




