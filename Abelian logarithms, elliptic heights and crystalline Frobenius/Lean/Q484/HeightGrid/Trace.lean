import Q484.HeightGrid.JetTransport
import Q484.Criterion.BuildTrace
import Q484.Criterion.RawApprox

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Criterion Q484.Spectral NumberField MvPolynomial
noncomputable section
variable {I J K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1600000 in
theorem marked_trace (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (x : MarkParam I J → K) (L : ℕ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) {F T A : Type} [Field F] [NumberField F] [Fintype T]
    (Y : T → ℝ) (j : T) (hj : Y j = 1) (hy : 1 ≤ frob Y)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : LocalData (aeval (projectMarks x) f) F T q R)
    (support : T → Finset ℤ) (coeff : T → ℤ → ℤ)
    (rounded : T → ℝ) (hround : rounded = fun i => dyadicTrunc (support i) (coeff i) m)
    (P : (T → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt Y P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (t overhead tol Dhalf : ℝ) (ht : 0 ≤ t) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : P Y = t * ideal)
    (s₀ : Finset (Ideal (RingOfIntegers F))) (ξ : F) (original : T → F)
    (lift : Ideal (RingOfIntegers F) → (MarkParam I J → Fin L) → F)
    (array : Ideal (RingOfIntegers F) → (MarkParam I J → Fin L) → T → F)
    (hX : B.X = rawTraceArray s₀ (fun _ => Finset.univ) ξ original lift array)
    (model : Ideal (RingOfIntegers F) → (MarkParam I J → Fin L) → EuclideanSpace ℂ T)
    (err : Ideal (RingOfIntegers F) → (MarkParam I J → Fin L) → ℝ) (α β : ℝ)
    (hα : ‖traceVector Y - rawVector ξ original‖ ≤ α)
    (he : ∀ v ∈ s₀, ∀ i, ‖rawVector (lift v i) (array v i) - model v i‖ ≤ err v i)
    (hβ : ‖(∑ v ∈ s₀, ∑ i, model v i) - traceVector rounded‖ ≤ β)
    (htotal : α + (∑ v ∈ s₀, ∑ i, err v i) + β ≤ tol)
    (models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : (MarkParam I J → Fin L) → MarkPower I J r, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      Nonempty (ModelData T rounded (P rounded) (t * ∑ i ∈ s, cost i) overhead))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card T) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card T) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    aeval (projectMarks x) f = 0 →
    Nonempty (TraceData (aeval (projectMarks x) f) W Φ (fun _ : Option (MarkParam I J → Fin L) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
  intro hzero
  refine ⟨buildTrace hzero W Φ _ _ _ _ radius Y j hj hy m q hm hq R frac B support coeff
    rounded hround P diam delta cmp s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ
    hdim hgap hideal hslack t overhead tol Dhalf ht hD hq' hY ?_ ?_ htol hsmall size small budget⟩
  · intro h y hw hk hc
    refine models h (fun i => y (some i)) (fun i => hw (some i)) (fun i => hk (some i)) ?_
    intro i
    have hz : gridTensor row col r U f a (none : Option (MarkParam I J → Fin L)) = 0 := by
      rw [gridTensor_eq]
      change markedSample r U (fun j => (a j : ℂ)) - (aeval (fun j => (a j : ℂ)) f /
        aeval (fun j => (a j : ℂ)) f) • markedSample r U (fun j => (a j : ℂ)) = 0
      rw [div_self ha, one_smul, sub_self]
    simpa only [transformedSample, hz, smul_zero, sub_zero, one_smul] using hc (some i)
  · rw [hX]
    exact rawApprox s₀ (fun _ => Finset.univ) ξ original lift array _ _ model err
      hα (fun v hv i _ => he v hv i) hβ htotal

end
end Q484.HeightGrid
