import Q484.JointCrystal.Arithmetic
import Q484.Criterion.RawApprox

namespace Q484.JointCrystal
open NumberField Q484.Spectral Q484.Criterion
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] 

set_option maxHeartbeats 1800000 in
theorem arithmetic_of_trace_samples {receiving : Prop}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E) 
    {F J A : Type} [Field F] [NumberField F] [Fintype J]
    (Y : J → ℝ) (j : J) (hj : Y j = 1) (hy : 1 ≤ frob Y)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : Residues receiving F J q R)
    (support : J → Finset ℤ) (coeff : J → ℤ → ℤ)
    (rounded : J → ℝ) (hround : rounded = fun i => dyadicTrunc (support i) (coeff i) m)
    (P : (J → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt Y P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (t overhead tol Dhalf : ℝ) (ht : 0 ≤ t) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : P Y = t * ideal)
    {L : Type} (places : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (original : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (array : Ideal (RingOfIntegers F) → L → J → F)
    (hX : rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = rawTraceArray places samples ξ original lift array)
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ J)
    (err : Ideal (RingOfIntegers F) → L → ℝ) (α β : ℝ)
    (hα : ‖traceVector Y - rawVector ξ original‖ ≤ α)
    (he : ∀ v ∈ places, ∀ i ∈ samples v,
      ‖rawVector (lift v i) (array v i) - model v i‖ ≤ err v i)
    (hβ : ‖(∑ v ∈ places, ∑ i ∈ samples v, model v i) - traceVector rounded‖ ≤ β)
    (htotal : α + (∑ v ∈ places, ∑ i ∈ samples v, err v i) + β ≤ tol)
    (models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      Nonempty (ModelData J rounded (P rounded) (t * ∑ i ∈ s, cost i) overhead))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  subst rounded
  refine ⟨{
    F := F
    J := J
    A := A
    Y := Y
    j := j
    hj := hj
    hy := hy
    q := q
    hm := hm
    hq := hq
    R := R
    frac := frac
    localInput := B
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
    t := t
    overhead := overhead
    tol := tol
    Dhalf := Dhalf
    ht := ht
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
  change frob (Y - (fun i => dyadicTrunc (support i) (coeff i) m) -
    fun i => (Algebra.trace ℚ F (rawTraceArray B.s B.samples B.ξ B.A B.lift B.T i) : ℝ)) ≤ tol
  rw [hX]
  exact rawApprox places samples ξ original lift array _ _ model err hα he hβ htotal

end Q484.JointCrystal



