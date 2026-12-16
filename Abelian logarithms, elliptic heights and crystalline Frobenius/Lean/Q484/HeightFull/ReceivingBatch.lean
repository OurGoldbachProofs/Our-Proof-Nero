import Q484.HeightGrid.ReceivingPaths
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
variable (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p]) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) (t d : ℕ)

set_option maxHeartbeats 4500000 in
inductive ReceivingBatch : Prop where
  | make {F X Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X] [Fintype Y]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (b : ℕ) (hdeg : b + fixedDegree row col r f a ≤ d)
    (hp : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ i j w, (P v i j w).totalDegree ≤ b)
    (A : Matrix X Y F) (B δ : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hf : ∀ v i j, ‖algebraMap F (receiveField F p place v) (A i j)‖ ≤ B v)
    (original : ∀ v, X → Y → Word I J r → receiveField F p place v)
    (hA : ∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w, original v i j w *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w)
    (he : ∀ v i j w, ‖original v i j w -
      eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))‖ ≤ δ v)
    (q : ℕ) (ξ : F)
    (hscale : ∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ * (δ v * B v ^ t) ≤ ‖algebraMap F (receiveField F p place v) ((2 : F) ^ q)‖) 
    (model : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) →
      F → EuclideanSpace ℂ ((Fin t → X) × (Fin t → Y)))
    (err : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → ℝ)
    (valid : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F → Prop)
    (select : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ i, ∀ b : F, ∃ z, z - b ∈
      sampleShift q (Q484.Upper.nodeRing F) (markedPaths row col r f a t d (P v) i) ∧
        ‖rawVector z (markedPaths row col r f a t d (P v) i) - model v i z‖ ≤ err v i ∧ valid v i z)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      localMultiple (2 ^ q) ((Q484.Upper.nodeRing F) m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ ij : (Fin t → X) × (Fin t → Y), pathTensor A ij.1 ij.2 ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1) (hy : 1 ≤ frob target)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < q)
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

    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ i, err v i) + β ≤ tol)
    (postSelect : ∀ lift : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
      (∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ i, valid v i (lift v i)) →
      ∃ (support : ((Fin t → X) × (Fin t → Y)) → Finset ℤ)
        (coeff : ((Fin t → X) × (Fin t → Y)) → ℤ → ℤ)
        (rounded : ((Fin t → X) × (Fin t → Y)) → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖(∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ i, model v i (lift v i)) - traceVector rounded‖ ≤ β ∧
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
    ReceivingBatch
set_option maxHeartbeats 4500000 in
theorem receiving_batch_trace
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (batch : ReceivingBatch row col r f a p x U W Φ radius t d)
    (hz : aeval (projectMarks x) f = 0) :
    Nonempty (TraceData (aeval (projectMarks x) f) W Φ (fun _ : Option (MarkParam I J → Fin (t*d+1)) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
  cases batch with
  | @make F X Y fieldF numberF finX decX finY Base fieldBase numberBase algebraBase place maxPlace lies
      P b hdeg hp A B δ hB hd hδ hf original hA he q ξ hscale model err valid select hξ hint
      S target j hj hy m hm' hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss
      hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β hα htotal
      postSelect htol hsmall size small budget =>
    exact grid_trace_receiving row col r f a p place x t d P b hdeg hp A B δ hB hd hδ hf original
      hA he q ξ hscale model err valid select hξ hint U ha W Φ radius target j hj hy m hm' hq
      value diam delta cmp steps cost u len C H γ ε scale data ideal loss hstep hu hlen hγ hdim
      hgap hideal hslack overhead tol Dhalf hD hq' hY α β hα htotal postSelect htol hsmall size small budget hz

end
end Q484.HeightGrid
