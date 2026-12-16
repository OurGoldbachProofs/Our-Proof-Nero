import Q484.HeightGrid.LocalData
import Q484.HeightGrid.Trace
import Q484.HeightGrid.Degree
import Q484.Criterion.SampleLifts

namespace Q484.HeightGrid
open Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 1800000 in
theorem grid_trace_of_selected_paths {E : Type} [Field E] [CharZero E] (x : MarkParam I J → E)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →ₐ[ℚ] K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ b : F, ‖σ v b‖ ≤ 1 → b ∈ R v.val)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (b : ℕ) (hdeg : b + fixedDegree row col r f a ≤ d) (hp : ∀ v : ↥s, ∀ i j w, (MvPolynomial.map (σ v).toRingHom
      (P v.val i j w)).totalDegree ≤ b)
    (z : ∀ v, MarkParam I J → K v) (hz : ∀ v, ∃ ι : E →ₐ[ℚ] K v, z v = ι ∘ x)
    (A : Matrix X Y F) (B δ : ↥s → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hf : ∀ v i j, ‖σ v (A i j)‖ ≤ B v)
    (original : ∀ v, X → Y → Word I J r → K v)
    (hA : ∀ v i j, σ v (A i j) = ∑ w, original v i j w *
      pureCoordinates (2*r) (direction I J (K v)) w)
    (he : ∀ v i j w, ‖original v i j w -
      eval (z v) (MvPolynomial.map (σ v).toRingHom (P v.val i j w))‖ ≤ δ v)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ (v : ↥s) u ij,
      ‖σ v (markedPaths row col r f a t d (P v.val) u ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖) 
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (model : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) →
      F → EuclideanSpace ℂ ((Fin t → X) × (Fin t → Y)))
    (err : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → ℝ)
    (valid : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ b : F, ∃ z, z - b ∈
      sampleShift q R (markedPaths row col r f a t d (P v) i) ∧
        ‖rawVector z (markedPaths row col r f a t d (P v) i) - model v i z‖ ≤ err v i ∧ valid v i z)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∀ ij : (Fin t → X) × (Fin t → Y), pathTensor A ij.1 ij.2 ∈ R m)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1) (hy : 1 ≤ frob target)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < q)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (diam delta : ℝ) (cmp : twoErrorAt target value diam delta)
    (steps : Finset S) (cost u len : S → ℝ) (C H γ ε scale data ideal loss : ℝ)
    (hstep : ∀ i ∈ steps, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ steps, u i = 1) (hlen : ∑ i ∈ steps, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - loss ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + loss ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : value target = t * ideal)
    (α β : ℝ)
    (hα : ‖traceVector target - rawVector ξ (fun ij => pathTensor A ij.1 ij.2)‖ ≤ α)

    (htotal : α + (∑ v ∈ s, ∑ i, err v i) + β ≤ tol)
    (postSelect : ∀ lift : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
      (∀ v ∈ s, ∀ i, valid v i (lift v i)) →
      ∃ (support : ((Fin t → X) × (Fin t → Y)) → Finset ℤ)
        (coeff : ((Fin t → X) × (Fin t → Y)) → ℤ → ℤ)
        (rounded : ((Fin t → X) × (Fin t → Y)) → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖(∑ v ∈ s, ∑ i, model v i (lift v i)) - traceVector rounded‖ ≤ β ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      Nonempty (ModelData ((Fin t → X) × (Fin t → Y)) rounded (value rounded)
        (t * ∑ i ∈ steps, cost i) overhead)))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    aeval (projectMarks x) f = 0 →
    Nonempty (TraceData (aeval (projectMarks x) f) W Φ (fun _ : Option (MarkParam I J → Fin (t*d+1)) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
  obtain ⟨B₀,_,_,_,lift,hX,herr⟩ := marked_local_data row col r f a x s R K σ hσ ultra hr
    t d P b hdeg hp z hz A B δ hB hd hδ hf original hA he q ξ bound hm hsize hscale hs loc
    (fun v i w => ‖rawVector w (markedPaths row col r f a t d (P v) i) - model v i w‖ ≤ err v i ∧ valid v i w)
    select hξ hint
  obtain ⟨support,coeff,rounded,hround,hβ,models⟩ := postSelect lift (fun v hv i => (herr v hv i).2)
  exact marked_trace row col r U f a ha x _ W Φ radius target j hj hy m q hm' hq R frac B₀
    support coeff rounded hround value diam delta cmp steps cost u len C H γ ε scale data ideal loss
    hstep hu hlen hγ hdim hgap hideal hslack t overhead tol Dhalf (by positivity) hD hq' hY s ξ
    (fun ij => pathTensor A ij.1 ij.2) lift (fun v => markedPaths row col r f a t d (P v))
    hX (fun v i => model v i (lift v i)) err α β hα (fun v hv i => (herr v hv i).1) hβ htotal models htol hsmall size small budget

end
end Q484.HeightGrid

