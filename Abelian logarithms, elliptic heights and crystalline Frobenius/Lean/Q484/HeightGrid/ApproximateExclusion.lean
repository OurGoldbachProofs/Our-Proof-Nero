import Q484.HeightGrid.AbsorbScalar
import Q484.HeightGrid.ArchEstimates
import Q484.HeightGrid.DenominatorBudget
import Q484.HeightGrid.CanonicalFrame
import Q484.HeightGrid.InverseBound
import Q484.HeightGrid.SeriesDenom
import Q484.HeightGrid.NodesFixed
import Q484.HeightGrid.SitePaths
import Q484.Readout.PairedCoordinates
import Q484.HeightGrid.ArithmeticTrace
import Q484.HeightGrid.CorrectedSite
import Q484.HeightGrid.StageNear
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem approximate_exclusion_residual {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (cut jetDegree : ℕ)
    (hdeg : cut + jetDegree + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) cut)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ cut →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
    (A : Matrix X Y F) (B δ ratio : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hr₀ : ∀ v, 0 ≤ ratio v) (hr₁ : ∀ v, ratio v < 1)
    (tail : ∀ v, B v * (ratio v)^(cut+1) ≤ δ v)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖emb v (x (.inl j))‖ ≤ R₀ v (.inl j) * ratio v)
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * ratio v)
    (coeff₀ : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ b ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h b))‖ * ∏ l, R₀ v ((series v.val i j w).index h b l) ≤ B v)
    (hA : ∀ v i j, ‖algebraMap F (receiveField F p place v) (A i j) - ∑ w,
      (∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w‖ ≤ δ v)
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
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*cut ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ cut degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1)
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
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (network : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∃ model : Ideal (𝓞 F) → (MarkParam I J → Fin (t*d+1)) → (F →ₐ[L] ℂ) → X → Y → ℂ,
      (∀ v ∈ primesOverFinset place (𝓞 F), ∀ i (φ : F →ₐ[L] ℂ) l k,
        ‖correctedSite row col r a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ i
          (P v l k) (y i) - model v i φ l k‖ ≤ tolerance) ∧
      Nonempty (SitePaths (primesOverFinset place (𝓞 F)) t m ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
        model value (t * ∑ i ∈ steps, cost i) overhead β))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    aeval (projectMarks x) f ≠ 0 := by
  intro hz
  have hne := (singleEmbeddingChoice imag hi σ₀).1
  have hradius : 0 ≤ radius := le_trans (by positivity) hrad₁
  have hU : ∀ v : ℂ × ℂ, Matrix.mulVec U (periodPair v) =
      periodPair (U.det • (canonicalFrame U hu₁).symm v) := (exists_frame U hu₁).choose_spec
  have hy : 1 ≤ frob target := by
    unfold frob
    rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h := Finset.single_le_sum (f := fun x => (target x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hj] at h
    exact h
  let b := cut + jetDegree
  have hp : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ b := by
    intro v hv i j w
    rw [hp₀ v hv]
    exact (series v i j w).trunc_degree c₀ cut jetDegree (degree v hv i j w)
  let raw := fun (v : ↥(primesOverFinset place (𝓞 F))) i j w =>
    ∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
      ((series v.val i j w).layer c₀ h))
  have hcut (v : ↥(primesOverFinset place (𝓞 F))) i j w :=
    (series v.val i j w).trunc_error c₀ cut (receive_ultra F p place v)
      (algebraMap F (receiveField F p place v)) (emb v ∘ x) (B v) (ratio v)
      (zero_le_one.trans (hB v)) (hr₀ v) (hr₁ v) (R₀ v) (pos₀ v) (hx₀ v) (hc₀ v) (coeff₀ v i j w)
  let original := fun (v : ↥(primesOverFinset place (𝓞 F))) i j =>
    absorbScalar r (algebraMap F (receiveField F p place v) (A i j)) (raw v i j)
  have exactA (v : ↥(primesOverFinset place (𝓞 F))) i j :
      algebraMap F (receiveField F p place v) (A i j) =
        ∑ w, original v i j w * pureCoordinates (2*r) (direction I J (receiveField F p place v)) w :=
    absorbScalar_eq r _ (raw v i j)
  have hf (v : ↥(primesOverFinset place (𝓞 F))) i j :
      ‖algebraMap F (receiveField F p place v) (A i j)‖ ≤ B v := by
    exact absorbScalar_bound r _ (raw v i j) (receive_ultra F p place v) (hA v i j) (hδ v)
      (zero_le_one.trans (hB v)) (fun w => (hcut v i j w).2)
  have he (v : ↥(primesOverFinset place (𝓞 F))) i j w :
      ‖original v i j w - eval (emb v ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))‖ ≤ δ v := by
    rw [hp₀ v.val v.property]
    exact absorbScalar_error r _ (raw v i j) (receive_ultra F p place v) (hA v i j) w _
      ((hcut v i j w).1.trans (tail v))
  let n := jetDenominator base₀ N₀ factor₀ cut degree₀ jetDegree
  have hn : 0 < n := jetDenominator_pos hbase₀ hN₀ _ _ _ _
  have clear : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, clearsGrid n (P v i j w) := by
    intro v hv i j w
    rw [hp₀ v hv]
    exact (integral₀ v hv i j w).clear
  let b₀ := gridDenominator row col r f a
  have hb₀ : 0 < b₀ := (fixed_grid_denominator row col r f a).choose_spec.1
  have fixed : ∀ w, clearsGrid b₀ (coefficients row col r f a F w) :=
    (fixed_grid_denominator row col r f a).choose_spec.2 F
  have stage := (Filter.eventually_atTop.1 (stage_near r row col polar modulus U v₁ z₁
    hmodulus hu₁ f a Φ ha read D₁)).choose_spec l₁ hl₁ H₁ ε₁ j₁ prev
  dsimp only at stage
  rw [← hW₁] at stage
  obtain ⟨strict,y,wy,ky,hclose⟩ := stage stable k₁ hk₁ hk₂ (t*d+1) hL₁
  have near := fun i => (hclose i).trans hrad₁
  obtain ⟨model₀,approx₀,⟨paths⟩⟩ := network y wy ky near
  have disc := jetDenominator_disc_budget (F := F) (degree := degree₀)
    hbase₀ hN₀ hb₀ h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost
  let frame := frameBudget row col U (t*d+1)
  have frame₀ := frameBudget_nonneg row col U (t*d+1)
  have frame₁ := frameBudget_bound row col U (t*d+1) (Nat.succ_pos _)
  let arch := archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) b
  have arch₀ := archBudget_nonneg row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) b
  have arch₁ := archBudget_bound row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (Nat.succ_pos _) b hp
  have estimates := arch_estimates row col r f a U (primesOverFinset place (𝓞 F)) P
    (t*d+1) (Nat.succ_pos _) b hp (pairedProlongation (F := F) L) t radius η _ _ hradius
    (hnear.trans (sub_le_self _ htolerance)) hbad hpaid
  let corrected := fun (v : Ideal (𝓞 F)) (i : MarkParam I J → Fin (t*d+1)) (σ : F →ₐ[ℚ] ℂ) l k =>
    pairedCoordinates (model₀ v i) σ (l,k)
  have hs : Nonempty (TraceData (aeval (projectMarks x) f) W Φ
      (fun _ : Option (MarkParam I J → Fin (t*d+1)) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
    refine arithmetic_trace row col r f a p place x emb t d P b hdeg hp A B δ hB hd hδ hf original exactA he
      q e den hden height hheight mult hmult hc hsmallLoc imag hi (pairedProlongation (F := F) L) pairedProlongation_good pairedProlongation_conj gain rad br cr dr charge
      hg hr hbase hcost fw corrected η hη hη' ht n b₀ hn hb₀ clear fixed disc ?_ hint U ha W Φ radius target
      j hj hy m hm' hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss
      hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β σ₀ hne M realError
      realErr hsz herr htotal ?_ htol hsmall size small budget hz
    · intro v hv i
      obtain ⟨norms,bad,total⟩ := estimates v hv
      have bound (σ : F →ₐ[ℚ] ℂ) := contract_node_bound row col r f a σ (t*d+1)
        (P v) i arch arch₀ (arch₁ v hv σ)
      refine ⟨?_,?_,?_⟩
      · intro σ hσ l k
        have aux₀ (φ : F →ₐ[L] ℂ) l k :=
          (correctedSite_error row col r f a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ hU i
            (P v l k) (y i) radius (near i)).trans
              ((mul_le_mul (Finset.sum_le_sum (fun w _ =>
                nodeMass_bound (φ.restrictScalars ℚ) (t*d+1) (P v l k w) i))
                (mul_le_mul_of_nonneg_right (inverse_node_bound row col modulus hmodulus (canonicalFrame U hu₁) U hu₁ hU
                  r (t*d+1) a i frame frame₀ frame₁) hradius)
                (mul_nonneg (norm_nonneg _) hradius)
                (Finset.sum_nonneg (fun w _ => (norm_nonneg _).trans
                  (nodeMass_bound (φ.restrictScalars ℚ) (t*d+1) (P v l k w) i)))).trans
                  ((mul_le_mul_of_nonneg_right (jetBudget_bound r (primesOverFinset place (𝓞 F)) P
                    (t*d+1) (Nat.succ_pos _) b hp v hv (φ.restrictScalars ℚ) l k)
                    (by positivity)).trans hnear))
        have aux (φ : F →ₐ[L] ℂ) l k :
            ‖(φ.restrictScalars ℚ) (eval (fun j => gridNode F (i j)) (contract row col r f a (P v l k))) -
              model₀ v i φ l k‖ ≤ η := by
          exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (aux₀ φ l k) (approx₀ v hv i φ l k)).trans
            (le_of_eq (sub_add_cancel η tolerance)))
        exact (norm_le_pi_norm _ (l,k)).trans (pairCoord_error imag hi
          (model₀ v i)
          (fun l k => eval (fun j => gridNode F (i j)) (contract row col r f a (P v l k)))
          hη aux σ (Finset.mem_filter.mp hσ).2)
      · refine (Finset.sum_le_sum ?_).trans bad
        intro σ _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound σ) t) (by positivity)
      · refine (Finset.sum_le_sum ?_).trans total
        intro σ _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (add_le_add (bound σ) le_rfl) t) (by positivity)) (by positivity)
    · intro lift valid
      obtain ⟨net⟩ := paths.network lift valid
      obtain ⟨support,coeff,rounded,hround,approx,model⟩ := net.select imag hi
      exact ⟨support,coeff,rounded,hround,approx,fun _ _ _ _ _ => model⟩
  obtain ⟨T⟩ := hs
  obtain ⟨T'⟩ := gridTensor_trace row col r U f a ha T
  apply T'.exclude hz strict
  intro i
  have h0 : projectMarks (fullPoint a (none : Option (MarkParam I J → Fin (t*d+1)))) =
      (fun j => (a j : ℂ)) := rfl
  cases i with
  | some i =>
    refine ⟨y i, ⟨wy i,ky i⟩, ?_⟩
    simpa only [transformedSample, one_smul, gridTensor_eq, h0] using near i
  | none =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    have h : aeval (projectMarks (fullPoint a (none : Option (MarkParam I J → Fin (t*d+1))))) f ≠ 0 := ha
    simpa only [transformedSample, one_smul, div_self h, sub_self, sub_zero, norm_zero] using hradius

set_option maxHeartbeats 11000000 in
theorem approximate_exclusion {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (cut jetDegree : ℕ)
    (hdeg : cut + jetDegree + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) cut)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ cut →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
    (A : Matrix X Y F) (B δ ratio : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hr₀ : ∀ v, 0 ≤ ratio v) (hr₁ : ∀ v, ratio v < 1)
    (tail : ∀ v, B v * (ratio v)^(cut+1) ≤ δ v)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖emb v (x (.inl j))‖ ≤ R₀ v (.inl j) * ratio v)
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * ratio v)
    (coeff₀ : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ b ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h b))‖ * ∏ l, R₀ v ((series v.val i j w).index h b l) ≤ B v)
    (hA : ∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w,
      (∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w)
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
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*cut ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ cut degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1)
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
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (network : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∃ model : Ideal (𝓞 F) → (MarkParam I J → Fin (t*d+1)) → (F →ₐ[L] ℂ) → X → Y → ℂ,
      (∀ v ∈ primesOverFinset place (𝓞 F), ∀ i (φ : F →ₐ[L] ℂ) l k,
        ‖correctedSite row col r a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ i
          (P v l k) (y i) - model v i φ l k‖ ≤ tolerance) ∧
      Nonempty (SitePaths (primesOverFinset place (𝓞 F)) t m ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
        model value (t * ∑ i ∈ steps, cost i) overhead β))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    aeval (projectMarks x) f ≠ 0 := by
  exact approximate_exclusion_residual
    row col r f a p place x emb t d P series c₀ cut jetDegree hdeg hp₀
    degree A B δ ratio hB hd hδ hr₀ hr₁ tail R₀ pos₀ hx₀
    hc₀ coeff₀ (fun v i j => by rw [hA v i j, sub_self, norm_zero]; exact (hd v).le) q e den hden height hheight mult hmult hc hsmallLoc imag
    hi gain rad br cr dr charge hg hr hbase hcost fw U ha
    W Φ radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁
    H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht
    base₀ N₀ factor₀ degree₀ hbase₀ hN₀ integral₀ cap h₁ h₂ h₃ h₄ h₅ fieldCost
    hqcost denCost tolerance htolerance hnear hbad hpaid hint target j hj m hm' hq
    value diam delta cmp steps cost u len C H γ ε scale data
    ideal loss hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD
    hq' hY α β σ₀ M realError realErr hsz herr htotal network htol hsmall
    size small budget

end
end Q484.HeightGrid

















