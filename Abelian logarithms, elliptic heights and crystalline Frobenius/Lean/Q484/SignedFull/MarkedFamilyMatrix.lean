import Q484.HeightGrid.MatrixTrace

namespace Q484.Signed
open Q484.HeightGrid Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
variable {K : Type} [Field K] [CharZero K] (x : MarkParam I J → K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (W : Submodule ℂ (MarkPower I J r))
    (Φ : MarkPower I J r →L[ℂ] ℂ) (radius : ℝ) (t d : ℕ)

set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

inductive CMMatrixBatch : Prop where
  | make {F X Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (emb : ∀ v, K →ₐ[ℚ] receiveField F p place v)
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
      eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))‖ ≤ δ v)
    (q : ℕ) (ξ : F)
    (hscale : ∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ * (δ v * B v ^ t) ≤ ‖algebraMap F (receiveField F p place v) ((2 : F) ^ q)‖) 
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[L] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (corrected : Ideal (𝓞 F) → (MarkParam I J → Fin (t*d+1)) → (F →ₐ[ℚ] ℂ) → X → Y → ℂ)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (estimates : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ node : MarkParam I J → Fin (t*d+1),
      let M := fun (σ : F →ₐ[ℚ] ℂ) (i : X) (j : Y) =>
        σ (eval (fun k => gridNode F (node k)) (contract row col r f a (P v i j)))
      (∀ ht : ∃ j, markedPaths row col r f a t d (P v) node j ≠ 0,
        discCost (shiftFraction q (markedPaths row col r f a t d (P v) node) ht) ≤ charge) ∧
      (∀ σ ∈ Finset.univ.filter good, ∀ i j, ‖M σ i j - corrected v node σ i j‖ ≤ η) ∧
      (∑ σ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) * ‖M σ‖ ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)) ∧
      (∑ σ ∈ Finset.univ.filter good, Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (‖M σ‖ + 1) ^ t)) ≤ (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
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

    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (postSelect : ∀ lift : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
      (∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ i, ∀ τ ∈ Finset.univ.filter good, ‖τ (lift v i)‖ ≤ (2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) →
      ∃ (support : ((Fin t → X) × (Fin t → Y)) → Finset ℤ)
        (coeff : ((Fin t → X) × (Fin t → Y)) → ℤ → ℤ)
        (rounded : ((Fin t → X) × (Fin t → Y)) → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖(∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ i, ∑ σ ∈ Finset.univ.filter good, σ (lift v i) • sampleTensorFrob slotCoord t (corrected v i σ)) - traceVector rounded‖ ≤ β ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      Nonempty (ModelData ((Fin t → X) × (Fin t → Y)) rounded (value rounded)
        (t * ∑ i ∈ steps, cost i) overhead)))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) : CMMatrixBatch

theorem CMMatrixBatch.trace
    (batch : CMMatrixBatch row col r f a x U W Φ radius t d)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (hz : aeval (projectMarks x) f = 0) :
    Nonempty (TraceData (aeval (projectMarks x) f) W Φ (fun _ : Option (MarkParam I J → Fin (t*d+1)) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
  cases batch with
  | @make F X Y fieldF numberF finX decX finY decY Base fieldBase numberBase algebraBase p prime place maxPlace lies
      emb P b hdeg hp A B δ hB hd hδ hf original hA he q ξ hscale L fieldL numberL algebraL dimL algebraC
      imag hi good decGood hgood hconj gain rad br cr dr charge hg hr hbase hcost fw corrected η hη hη'
      estimates hξ hint S target j hj hy m hm' hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss
      hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β hα htotal
      postSelect htol hsmall size small budget =>
    exact grid_trace_from_matrices row col r f a p place x emb t d P b hdeg hp A B δ hB hd hδ hf original
      hA he q ξ hscale imag hi good hgood hconj gain rad br cr dr charge hg hr hbase hcost fw corrected η hη hη'
      estimates hξ hint U ha W Φ radius target j hj hy m hm' hq value diam delta cmp steps cost u len C H γ ε
      scale data ideal loss hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β hα htotal
      postSelect htol hsmall size small budget hz

end
end Q484.Signed
