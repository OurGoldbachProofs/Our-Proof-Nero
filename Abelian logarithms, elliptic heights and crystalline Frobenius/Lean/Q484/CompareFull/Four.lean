import Q484.CompareFull.Orbit
import Q484.CompareFull.TestDistance
import Q484.CompareFull.TestBudget
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384



open Q484.Stopping

def Four {k d N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D b : ℝ) (m : ℕ) (y : (Fin k → Fin d) → ℂ) : Prop :=
  ∃ (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) (w : ℕ), 0 < w ∧
    ∃ v : Module.Basis (Fin w) ℤ (lattice W), (∀ j, ‖(v j).val‖ ≤ b) ∧
    D ≤ ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ) ∧
    Metric.infDist (WithLp.toLp 2 y)
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))

def Close {k d N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η ε : ℝ) (y : (Fin k → Fin d) → ℂ) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), satisfies S D η W ∧
    Metric.infDist (WithLp.toLp 2 y)
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ ε

theorem fourBoth {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)

    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i))) (t : ℝ) :
    ∀ᶠ j in atTop, ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (y : (Fin k → Fin d) → ℂ), Four S (D j) (b j) (M j) y →
      let P := (M j:ℝ)*(D j)^(2*exponent d k)
      Close S (D j) (1/2) ((2:ℝ)^(-2*P)) y ∧
      Close S (D j) (1/2) ((2:ℝ)^(-(P*smoothR (M j)^t))) y := by
  have hk₀ : 0 < k := by omega
  have ha : 0 < exponent d k := by unfold exponent; positivity
  filter_upwards [testBudget hdim hk₀ hb hlog hd, testDistance hm hd hr hl ha t] with j budget dist
  rintro N S y ⟨W,w,hw,v,hv,hidx,hclose⟩
  have h := budget N S W w hw v hv hidx
  exact ⟨⟨W,h,hclose.trans dist.1⟩,⟨W,h,hclose.trans dist.2⟩⟩

def OrbitFour (M : ℕ → ℕ) (D : ℕ → ℝ) (k d e : ℕ) (C : ℝ)
    (len power : ℕ) (b : ℕ → ℝ) (E z K₀ C₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let radius := smoothR (M j)
    ∀ (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F]
    [Algebra B F] [IsScalarTower ℚ B F] [Fintype (F ≃ₐ[B] F)]
    (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (hOrig : H ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : B) (hi : (σ₀ (algebraMap B F imag)).im ≠ 0)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)))
    (g : (F ≃ₐ[B] F) → (Matrix (Fin d) (Fin d) (ZMod (M j ^ k)))ˣ)
    (direction : Fin d → ℂ)
    (model : ∀ γ : F ≃ₐ[B] F, γ ≠ 1 →
      PhysicalAt k d len (M j) (D j) E z (initial j) none power K₀ C₀ (relabelGroup (g γ) S)
        (fun a => ∏ r, direction (a r)) (samples.map (orbitEmbedding σ₀ γ))),
    ((Finset.univ.filter (fun γ : F ≃ₐ[B] F =>
      γ ≠ 1 ∧ Four (relabelGroup (g γ) S) (D j) (b j) (M j) (fun a => ∏ r, direction (a r)))).card : ℝ) <
        D j ^ (-exponent d k) * (Module.finrank ℚ F : ℝ)

theorem orbitFour {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e : ℕ) (C : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (len power : ℕ) (E z c K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i))) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (hinit : ∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) :
    ∀ᶠ j in atTop, OrbitFour M D k d e C len power b E z K₀ C₀ initial j := by
  filter_upwards [orbitEstimate hm hd hr hl hk hdim e C targets data ext flux seed len power
      (1/2) E z c K₀ C₀ initial (by norm_num) hz hE hc hzc hC₀ hinit,
    fourBoth hm hd hr hl hk hdim hb hlog 1] with j h four
  unfold OrbitFour
  intro U u radius B F _ _ _ _ _ _ _ m n N ℓ hfield fw samples G hG clear H height hH hOrig
    σ₀ imag hi X hx Z hz₀ approx S g direction model
  refine lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (h B F m n N ℓ hfield fw samples G hG clear H height hH hOrig
      σ₀ imag hi X hx Z hz₀ approx S g direction model)
  intro γ hγ
  obtain ⟨hu,hne,ht⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hu,hne,(four _ _ ht).1⟩

#print axioms fourBoth
#print axioms orbitFour
end Q484.CompareFull
