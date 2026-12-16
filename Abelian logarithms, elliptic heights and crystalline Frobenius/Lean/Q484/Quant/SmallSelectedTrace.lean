import Q484.Quant.SmallBuild
import Q484.Criterion.IdentityTrace
import Q484.Criterion.SelectedTrace

namespace Q484.Quant
open NumberField Q484.Criterion Q484.Spectral Q484.Tensor

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/-- Reindex the residual estimate along with the trace array. -/
def smallStreamData {fp : K} {F : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F} {s d t : ℕ}
    (B : SmallLocalData fp F (StationStreams s d t) q R) :
    SmallLocalData fp F (ChainEntries s d t) q R where
  L := B.L
  s := B.s
  samples := B.samples
  ξ := B.ξ
  A := B.A ∘ (streamEntries s d t).symm
  lift := B.lift
  T := fun v i => B.T v i ∘ (streamEntries s d t).symm
  c := B.c
  D := B.D
  hden := fun M hm v hv i hi x hx j => B.hden M hm v hv i hi x hx ((streamEntries s d t).symm j)
  hzero := B.hzero
  hcong := B.hcong
  hres := fun h M hs hm j => B.hres h M hs hm ((streamEntries s d t).symm j)
  hout := fun M hm hs j => B.hout M hm hs ((streamEntries s d t).symm j)
  residual := fun M hs hm j => B.residual M hs hm ((streamEntries s d t).symm j)

/-- Trace construction on the actual shared-index identity array. -/
theorem smallIdentityTrace {fp : K}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z : I → E)
    (a : I) (radius : ℝ) {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : SmallLocalData fp F (ChainEntries bits width copies) q R)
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
      (∀ i, ‖transformedSample d f Z a i - y i‖ ≤ radius) →
      Nonempty (ModelData (ChainEntries bits width copies) rounded (P rounded) ((copies : ℝ) * ∑ i ∈ s, cost i) overhead))
    (model : Ideal (RingOfIntegers F) → B.L → EuclideanSpace ℂ (ChainEntries bits width copies))
    (err : Ideal (RingOfIntegers F) → B.L → ℝ)
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies) - rawVector B.ξ B.A‖ ≤ a₀)
    (he : ∀ v ∈ B.s, ∀ i ∈ B.samples v, ‖rawVector (B.lift v i) (B.T v i) - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ B.s, ∑ i ∈ B.samples v, model v i) - traceVector rounded‖ ≤ b₀)
    (herr : a₀ + (∑ v ∈ B.s, ∑ i ∈ B.samples v, err v i) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    ∃ T : TraceData fp W Φ d f Z a radius, TraceCongruences T := by
  let j : ChainEntries bits width copies := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hj := (identityPower_slice bits width copies j).mpr (fun _ => ⟨rfl,rfl,rfl⟩)
  exact buildSmallTrace W Φ d f Z a radius _ j hj (identityPower_frob bits width copies hd)
    m q hm hq R frac B support coeff rounded hround P diam delta cmp s cost u len
    C H γ ε scale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack
    copies overhead tol Dhalf (by positivity) hD hq' hY models
    (rawApprox B.s B.samples B.ξ B.A B.lift B.T _ rounded model err ha he hb herr) htol hsmall size small budget


/-- Construct the obstruction from the raw array returned by assemble_selected_path. -/
theorem smallSelectedTrace {fp : K}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z : I → E)
    (a : I) (radius : ℝ) {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : SmallLocalData fp F (StationStreams bits width copies) q R)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → StationStreams bits width copies → F)
    (hX : B.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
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
      (∀ i, ‖transformedSample d f Z a i - y i‖ ≤ radius) →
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
    ∃ T : TraceData fp W Φ d f Z a radius, TraceCongruences T := by
  let j : ChainEntries bits width copies := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hj := (identityPower_slice bits width copies j).mpr (fun _ => ⟨rfl,rfl,rfl⟩)
  refine buildSmallTrace W Φ d f Z a radius _ j hj (identityPower_frob bits width copies hd)
    m q hm hq R frac (smallStreamData B) support coeff rounded hround P diam delta cmp s cost u len
    C H γ ε scale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack
    copies overhead tol Dhalf (by positivity) hD hq' hY models
    ?_ htol hsmall size small budget
  change frob (identityPower bits width copies - rounded - fun j =>
    (Algebra.trace ℚ F ((smallStreamData B).X j) : ℝ)) ≤ tol
  rw [← frob_relabel (streamEntries bits width copies)]
  have eq : (identityPower bits width copies - rounded - fun j =>
      (Algebra.trace ℚ F ((smallStreamData B).X j) : ℝ)) ∘ streamEntries bits width copies =
      (identityPower bits width copies ∘ streamEntries bits width copies) -
      (rounded ∘ streamEntries bits width copies) - fun j =>
        (Algebra.trace ℚ F (B.X j) : ℝ) := by
    funext j
    simp [smallStreamData, SmallLocalData.X, rawTraceArray]
  rw [eq, hX]
  exact rawApprox places (fun _ => Finset.univ) ξ original lift T _ _ model err ha
    (fun v hv i _ => he v hv i) hb herr

end Q484.Quant

