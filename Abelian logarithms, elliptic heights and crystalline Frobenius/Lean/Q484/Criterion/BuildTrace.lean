import Q484.Criterion.TraceData
import Q484.Criterion.LocalData
import Q484.Criterion.ModelData
import Q484.Criterion.Rounding
import Q484.Criterion.TraceATG

namespace Q484.Criterion
open NumberField Q484.Spectral

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/-- At a hypothetical zero, assemble the trace from the scalar congruences,
the dyadic Laurent coefficients and the polynomial models of corrected samples.
The comparison at a fixed placement is the ATG input. -/
noncomputable def buildTrace {fp : K} (hzero : fp = 0)
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z : I → E)
    (a : I) (radius : ℝ) {F J A : Type} [Field F] [NumberField F] [Fintype J]
    (Y : J → ℝ) (j : J) (hj : Y j = 1) (hy : 1 ≤ frob Y)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : LocalData fp F J q R)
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
    (models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖transformedSample d f Z a i - y i‖ ≤ radius) →
      Nonempty (ModelData J rounded (P rounded) (t * ∑ i ∈ s, cost i) overhead))
    (herr : frob (Y - rounded - fun i => (Algebra.trace ℚ F (B.X i) : ℝ)) ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    TraceData fp W Φ d f Z a radius := by
  let G := fun i => (Algebra.trace ℚ F (B.X i) : ℝ)
  have hp : 0 < frob Y := lt_of_lt_of_le zero_lt_one hy
  have hn : 0 ≤ frob (Y - rounded - G) := Real.sqrt_nonneg _
  have he := (div_le_iff₀ hp).mpr (herr.trans (le_mul_of_one_le_right (hn.trans herr) hy))
  have hr := div_nonneg hn hp.le
  have hs := (add_le_add (alpha_le _ _ hr he) (beta_le _ _ _ hm hD hq')).trans_lt hsmall
  have he' : ∑ i, (Y i - (Algebra.trace ℚ F (B.X i) : ℝ) - rounded i)^2 < 1 := by
    have h : frob (Y - rounded - G) < 1 := herr.trans_lt htol
    unfold frob at h
    rw [Real.sqrt_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
      one_pow, sub_right_comm Y rounded G] at h
    exact h
  exact {
    F := F, J := J, A := A, Y := Y, rounded := rounded, X := B.X
    j := j, hj := hj, q := q, hq := hq, R := R, frac := frac
    congruent := B.congruent j, err := he', s := s, cost := cost, u := u, len := len
    C := C, H := H, γ := γ, ε := ε, scale := scale, data := data, ideal := ideal
    δ := δ, hstep := hstep, hu := hu, hlen := hlen, hγ := hγ, hdim := hdim
    hgap := hgap, hideal := hideal, hslack := hslack, t := t, z := P rounded
    B₁ := diam * (Real.log (Fintype.card J) / Real.log 2)
    B₂ := delta * (Real.log 3 / Real.log 2), overhead := overhead
    r := frob (Y - rounded - G) / frob Y, tol := tol, m := m, Dhalf := Dhalf
    ht := ht, hr := hr, he := he, hm := hm, hD := hD, hq' := hq'
    interp := fun h y hw hk hc => (Classical.choice (models h y hw hk hc)).bound
    atg := traceData_atg Y rounded B.X P diam delta t ideal hY cmp m q hq
      (fun i => by rw [hround]; exact dyadicTrunc_denominator _ _ _) R frac
      (fun i => B.congruent i hzero) _ rfl hs
    size := size, small := small, budget := budget }

end Q484.Criterion
