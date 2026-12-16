import Q484.CompareFull.Galois
import Q484.QuantFull.ThetaPhysical
import Q484.ThetaPlace.SingleSize
namespace Q484.QuantTheta
open Q484.TraceNext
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


/-- At a level, one physical realization for each orbit element suffices for
every choice of the exceptional rational spaces. -/
def OrbitEstimate (θ : ℝ) (M : ℕ → ℕ) (D : ℕ → ℝ) (k d e : ℕ) (C : ℝ)
    (len power : ℕ) (η E z K₀ C₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ) : Prop :=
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
      PhysicalAt θ k d len (M j) (D j) E z (initial j) none power K₀ C₀ (relabelGroup (g γ) S)
        (fun a => ∏ r, direction (a r)) (samples.map (orbitEmbedding σ₀ γ))),
    ((Finset.univ.filter (fun γ : F ≃ₐ[B] F =>
      γ ≠ 1 ∧ Q484.QuantTheta.moving θ (m := M j) S g direction (D j) η γ)).card : ℝ) <
        D j ^ (-exponent d k) * (Module.finrank ℚ F : ℝ)

theorem orbitEstimate {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e : ℕ) (C : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (len power : ℕ) (η E z c K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (hinit : ∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) :
    ∀ᶠ j in atTop, OrbitEstimate θ M D k d e C len power η E z K₀ C₀ initial j := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_,_,both⟩ := Q484.ThetaPlace.arithmeticFromSingleRegisters ht ht1 hm hd hr hl hk hdim 2 e C 0 0 0
    le_rfl le_rfl targets data ext flux seed
  filter_upwards [both len power η E z c K₀ C₀ initial hη hz hE hc hzc hC₀ hinit,
    Q484.ThetaPlace.singlePresentationSize ht ht1 hm hd hr hl hk hdim, hd.eventually (eventually_gt_atTop 0)]
    with j excl dims hdj
  unfold OrbitEstimate
  intro U u radius B F _ _ _ _ _ _ _ m n N ℓ hfield fw samples G hG clear H height hH hOrig
    σ₀ imag hi X hx Z hz₀ approx S g direction model
  let bad := Finset.univ.filter (fun γ : F ≃ₐ[B] F =>
    γ ≠ 1 ∧ Q484.QuantTheta.moving θ (m := M j) S g direction (D j) η γ)
  have h1 : 1 ∉ bad := by simp [bad]
  let reps := bad.image (orbitEmbedding σ₀)
  obtain ⟨card,sep,away,hne⟩ := Q484.CompareFull.galoisReps σ₀ imag hi bad h1
  have nodes : ∀ σ ∈ reps, Q484.ThetaPlace.SinglePresented θ k d len (M j) (D j) η E z (initial j)
      none power K₀ C₀ (samples.map σ) := by
    intro σ hσ
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨_,hγ',W,hw,hclose⟩ := Finset.mem_filter.mp hγ
    exact (model γ hγ').single W hw hclose
  by_contra! h
  change D j ^ (-exponent d k) * (Module.finrank ℚ F : ℝ) ≤ (bad.card:ℝ) at h
  have hpos : 0 < D j ^ (-exponent d k) * (Module.finrank ℚ F : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hdj _) (Nat.cast_pos.mpr (Module.finrank_pos))
  have hcard : 0 < (reps.card:ℝ) := by rw [show reps.card = bad.card from card]; exact hpos.trans_le h
  obtain ⟨σ,hσ⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard)
  obtain ⟨hdim₀,hw⟩ := dims (nodes σ hσ)
  refine excl.1 F m n N ℓ hfield hdim₀ hw fw samples G hG clear H height hH σ₀ hne
    X hx Z hz₀ approx reps sep away (D j ^ (-exponent d k)) ?_ hOrig le_rfl nodes
  exact h.trans (by rw [show reps.card = bad.card from card]; linarith only [Nat.cast_nonneg (α := ℝ) bad.card])

#print axioms orbitEstimate
end Q484.QuantTheta

