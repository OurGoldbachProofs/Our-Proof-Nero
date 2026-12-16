import Q484.ExtensionsFull.OrbitGrid
import Q484.ExtensionsFull.OrbitPrice
import Q484.ExtensionsFull.ReceiverBudget
namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.General Q484.Compression
set_option synthInstance.maxSize 8192
theorem orbitAsymptotic {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η localExp : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    {Γ : Type*} (plane : PlanarInput Γ) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ Ecore : ℝ, ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := Q484.Scales.precision α (M j) (D j)
    let radius := smoothR (M j)
    let Q := (2:ℝ)^(scale * radius^E)
    let H := (2:ℝ)^((M j:ℝ)*radius^localExp)
    let δ := (2:ℝ)^(-30*scale)
    let tol := (2:ℝ)^(-3*scale*radius^(max (E+3) exponent + 2))
    let L := k*(3*2^k)
    ∀ (F V : Type) [Field F] [NumberField F] [Fintype V] [DecidableEq V] (size d : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(A*u))

    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (K v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) / 2 ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (X : Type) [Fintype X] [DecidableEq X]
    (Ξ Core Copies Rep : Type) [Fintype Core] [DecidableEq Core]
    [Fintype Copies] [DecidableEq Copies] [Fintype Rep] [DecidableEq Rep]
    (r r₁ bits U₀ M₀ T m₂ : ℕ) (y : ℝ)
    (encode : Fin (m*ℓ) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (realLetters : Ξ → Matrix X X F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial V F))
    (digitsOf : Fin (m*ℓ) × Bool → ℤ → List Ξ)
    (u₀ : Fin (m*ℓ) × Bool → ℕ → ℤ)
    (weights : Fin (m*ℓ) × Bool → ℕ → F)
    (c : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F)
    (hu : ∀ a b, b ∈ waveIndices y → |u₀ a b| ≤ (2:ℤ)^waveBit a * ⌊y^3/2⌋₊)
    (hmem : ∀ a z, ∀ q ∈ digitsOf a z, ∃ l, boundedLetter m₂ l ∧ encode a l = q)
    (hrep : ∀ a z, |z| ≤ (2:ℤ)^waveBit a * ⌊y^3/2⌋₊ →
      ∃ f : Fin k → ℤ, digitsOf a z = (digitLetters m₂ f).map (encode a))
    (hh : WholeHeight bits U₀ M₀ T r weights c out input)
    (hrank : ∀ a (τ : F →+* ℂ), ((c a).map τ).rank ≤ r) (hcost : r ≤ r₁),
    let ops := fun a => (∑ b ∈ waveIndices y, weights a b •
      ((digitsOf a (u₀ a b)).map realLetters).prod) + c a
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (reps : Ideal (𝓞 F) → (V → Fin size) → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ a b, |(grid v a b : ℝ)| ≤ gridBound)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((m*ℓ+2)*(L*d)) < size)
    (x : ∀ v, V → K v)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H)
    (hw : ∀ v a b, ‖embed v (weights a b)‖ ≤ H)
    (hc : ∀ v a i j, ‖embed v (c a i j)‖ ≤ H)
    (hm : ∀ v a l, boundedLetter m₂ l → ∀ i j, ‖embed v (realLetters (encode a l) i j)‖ ≤ H)
    (heval : ∀ v a l, boundedLetter m₂ l → ∀ i j, ‖embed v (realLetters (encode a l) i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (letters v.val (encode a l) i j))‖ ≤ δ)
    (mass : ℝ) (hmass : 0 ≤ mass)
    (single : ∀ v ∈ places, ∀ a l, boundedLetter m₂ l → ∀ i j,
      let f := letters v (encode a l) i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ f.support, ‖τ (f.coeff e)‖ ≤ mass)
    (R : Ideal (𝓞 F)) (den : ↥places → Ideal (𝓞 F)) (hR : R ≠ ⊥) (hden : ∀ v, den v ≠ ⊥)
    (dw : ∀ a b, IdealClears R (weights a b)) (dc : ∀ a i j, IdealClears (R^2) (c a i j))
    (do₀ : ∀ i j, IdealClears R (out i j)) (di : ∀ i j, IdealClears R (input i j))
    (de : ∀ v a l, boundedLetter m₂ l → ∀ i j e,
      IdealClears (den v) ((letters v.val (encode a l) i j).coeff e)),
    let opBound := (1+(Fintype.card X:ℝ)*mass)^L * (max 1 gridBound)^(L*d)
    ∀ (hpr : normalizedLogNorm R / Real.log 2 ≤ scale * radius^E)
    (hpd : ∀ v, normalizedLogNorm (den v) / Real.log 2 ≤ scale * radius^E)
    (b₁ : ℝ) (hU : 1 ≤ U)
    (hwQ : ((waveIndices y).card:ℝ) ≤ Q) (hdim : (Fintype.card X:ℝ) ≤ Q)
    (hrQ : (r:ℝ) ≤ Q) (hop : opBound ≤ Q)
    (hcQ : (2:ℝ)^(2*U₀+2*M₀+T+1) ≤ Q) (hmQ : (2:ℝ)^M₀ ≤ Q)
    (hlen : L ≤ U) (hUQ : (U:ℝ)+1 ≤ Q) (hsteps : m*ℓ ≤ U)
    (hcore : (Fintype.card Core:ℝ) ≤ Q)
    (fiber : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map
        (MvPolynomial.eval (fun a => (grid v a (i a) : F))))
        σ.toRingHom encode Core Copies Rep U r₁ y ((2:ℝ)^((M j:ℝ)^(10:ℝ)))
          ((2:ℝ)^(scale * radius^Ecore)) b₁ (tol+tol)),
    let a := Fintype.card Copies
    let b := Fintype.card Rep
    let f := Fintype.card Core
    let ρ := ⌊(a:ℝ)*b*f*((U:ℝ)^500)⁻¹⌋₊
    0 < a ∧ 0 < b ∧ 0 < f ∧
      logb 2 ((a:ℝ)*b*f) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 a - 2 * logb 2 f ∧
      (ρ:ℝ) / ((a:ℝ)*b*f) ≤ ((U:ℝ)^500)⁻¹ → False := by
  obtain ⟨exponent,he,run⟩ := orbitGridObstruction h hk ha p e C (E+3) A η (by positivity) hη plane
  refine ⟨exponent,he,fun Ecore => ?_⟩
  filter_upwards [run Ecore,orbitPrice h ha k E hE,receiverBudget h k ha localExp,
    h.m_top.eventually (eventually_ge_atTop 2), h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with j elim price receive hm₀ hD hR₀
  intro U u t scale radius Q H δ tol L F V _ _ _ _ size d m n N ℓ hfield hL hdim0 hwidth
    fw places hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X _ _ Ξ Core Copies Rep _ _ _ _ _ _ r r₁ bits U₀ M₀ T m₂ y encode realLetters letters digitsOf
    u₀ weights c out input hu hmem hrep hh hrank hcost ops original origDen hne0 clear0 n₀ height0 hH₀
    hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight grid gridBound hgrid hinj hsize x
    ho hi hw hc hm heval mass hmass single R den hR hden dw dc do₀ di de opBound hpr hpd b₁
    hU hwQ hdim hrQ hop hcQ hmQ hlen hUQ hsteps hcore fiber a b f ρ shape
  obtain ⟨hH,hδ,hδ₁,hlocal,hloss,hbudget⟩ := receive L (m*ℓ) hU hlen hsteps
  have hr : 2 ≤ radius := hR₀
  have hr₁ : 1 ≤ radius := by linarith
  have hp : 2 ≤ scale := by
    unfold scale precision
    exact (show (2:ℝ) ≤ M j by exact_mod_cast hm₀).trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hD) (by positivity)))
  have hp₀ : 0 ≤ scale := by linarith
  let Q' := (2:ℝ)^(scale * radius^(E+3))
  have hq : Q + 4 ≤ Q' := by
    have h₁ : 2 ≤ scale * radius^E :=
      hp.trans (le_mul_of_one_le_right hp₀ (Real.one_le_rpow hr₁ hE))
    have h₂ : 4 ≤ Q := (by norm_num : (4:ℝ) ≤ (2:ℝ)^(2:ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁)
    calc
      _ ≤ Q * 2 := by linarith
      _ = (2:ℝ)^(scale * radius^E + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Real.rpow_add (by linarith : 0 < radius),← mul_assoc]
        have h₃ : 2 ≤ radius^(3:ℝ) :=
          hr.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num : (1:ℝ) ≤ 3))
        nlinarith
  have hqq : Q ≤ Q' := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans hq
  have hq₁ : 1 ≤ Q' := (le_add_of_nonneg_left (Nat.cast_nonneg U)).trans (hUQ.trans hqq)
  have ht : tol ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hbig : opBound + (tol+tol) + (tol+tol) ≤ Q' := by linarith only [hop,hq,ht]
  have hqc : Q' ≤ (2:ℝ)^(scale * radius^(max (E+3) Ecore)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_left _ _)) hp₀)
  refine elim F V size d m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense
    prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ X Ξ Core Copies Rep
    r r₁ bits U₀ M₀ T m₂ y encode realLetters letters digitsOf u₀ weights c out input
    hu hmem hrep hh hrank hcost origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀
    approx reps hsep hweight grid gridBound hgrid hinj hsize x (fun _ => H) (fun _ => H)
    (fun _ => H) (fun _ => H) (fun _ => δ) (fun _ => hH) (fun _ => zero_le_one.trans hH)
    (fun _ => zero_le_one.trans hH) (fun _ => hH) (fun _ => hδ) (fun _ => hδ₁)
    ho hi hw hc hm heval (fun _ => hlocal) (fun _ => hloss) (fun _ => hbudget)
    mass hmass single R den hR hden dw dc do₀ di de ?_ ((2:ℝ)^((M j:ℝ)^(10:ℝ))) ((2:ℝ)^(scale * radius^Ecore)) b₁ Q' (by positivity) (by positivity)
    hq₁ hbig hU (hwQ.trans hqq) (hdim.trans hqq) (hrQ.trans hqq) le_rfl (hcQ.trans hqq)
    (hmQ.trans hqq) hlen (hUQ.trans hqq) hsteps ((hcore.trans hqq).trans hqc) ?_ ?_ fiber shape
  · intro v
    exact price R (den v) bits U₀ M₀ T _ _ r L (m*ℓ) opBound hpr (hpd v) hwQ hdim hrQ
      (by unfold opBound; positivity) hop hcQ hmQ hlen hsteps
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_right _ _)) hp₀)
  · have h₁ : ((M j:ℝ)^(10:ℝ)) = ((M j^10 : ℕ):ℝ) := by
      rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    exact le_of_eq ((congrArg (fun y : ℝ => (2:ℝ)^y) h₁).trans (Real.rpow_natCast _ _))

#print axioms orbitAsymptotic
end Q484.ExtensionsFull




