import Q484.HeightFull.ReceivingBatch
import Q484.HeightGrid.MatrixTrace
import Q484.HeightGrid.NodesCost
import Q484.HeightGrid.Multiplier
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 4500000 in
theorem receive_batch_arithmetic {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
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
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (height : ℝ) (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (hsmallLoc : ∀ v, (2 : ℝ)^height * (δ v * B v ^ t) ≤ 1)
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
    (ht : 0 < t) (n b₀ : ℕ) (hn : 0 < n) (hb₀ : 0 < b₀)
    (clear : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, clearsGrid n (P v i j w))
    (fixed : ∀ w, clearsGrid b₀ (coefficients row col r f a F w))
    (disc : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * Real.logb 2 ((n*b₀ : ℕ) : ℝ) ≤ charge)
    (estimates : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ node : MarkParam I J → Fin (t*d+1),
      let M := fun (σ : F →ₐ[ℚ] ℂ) (i : X) (j : Y) =>
        σ (eval (fun k => gridNode F (node k)) (contract row col r f a (P v i j)))
      (∀ σ ∈ Finset.univ.filter good, ∀ i j, ‖M σ i j - corrected v node σ i j‖ ≤ η) ∧
      (∑ σ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) * ‖M σ‖ ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)) ∧
      (∑ σ ∈ Finset.univ.filter good, Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (‖M σ‖ + 1) ^ t)) ≤ (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) {S : Type}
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
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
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
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    ReceivingBatch row col r f a p x U W Φ radius t d := by
  obtain ⟨ξ,hscale,hξ,hα⟩ := marked_multiplier (F := F) (T := (Fin t → X) × (Fin t → Y)) p place fw q e den hden height hheight mult hmult hc
    (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) target σ₀ hne realErr hsz (fun v => δ v * B v ^ t)
    (fun v => mul_nonneg (hd v).le (pow_nonneg (zero_le_one.trans (hB v)) t)) hsmallLoc
  have cancel : mult • (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) =
      (fun ij => pathTensor A ij.1 ij.2) := by
    funext ij
    exact mul_inv_cancel_left₀ hmult _
  rw [cancel] at hα
  refine ReceivingBatch.make place P b hdeg hp A B δ hB hd hδ hf original hA he q ξ hscale
    (fun v i z => ∑ σ ∈ Finset.univ.filter good, σ z • sampleTensorFrob slotCoord t (corrected v i σ))
    (fun _ _ => (2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) +
      (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))
    (fun _ _ z => ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
    ?_ hξ ?_ target j hj hy m hm' hq value diam delta cmp
    steps cost u len C H γ ε scale data ideal loss hstep hu hlen hγ hdim hgap hideal hslack
    overhead tol Dhalf hD hq' hY α β (hα.trans herr) htotal postSelect htol hsmall size small budget
  · intro v hv node
    obtain ⟨near,bad,total⟩ := estimates v hv node
    exact marked_matrix_select row col r f a imag hi q t d (P v) node good hgood hconj
      gain rad br cr dr charge hg hr hbase hcost fw
      (marked_disc_cost row col r f a q t d ht (P v) node n b₀ hn hb₀ (clear v hv) fixed charge disc)
      (corrected v node) hη hη' near bad total
  · intro m hm hm' ij
    unfold pathTensor
    simp only [Matrix.of_apply]
    exact (Q484.Upper.nodeRing F m).prod_mem (fun k _ => hint m hm hm' (ij.1 k) (ij.2 k))

end
end Q484.HeightGrid
