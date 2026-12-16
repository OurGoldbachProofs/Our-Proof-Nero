import Q484.CompareFull.SingleBudget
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
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
theorem modelMoving {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z)
    {c₀ : ℕ} (hc₀ : 0 < c₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    ∀ [NeZero N] [Nonempty β] {G K L : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
    [Fintype (K ≃ₐ[L] K)] (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h₀ : (Fin k → Fin d) → K) (hsampled : sampledBounds (globalFullTransform U (fun i => σ₀ (h₀ i))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (hdv : ∀ i, (c₀:K)*h₀ i ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalModel (D i) E none power K₀ C₀ (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom q χ h₀ ζ left) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ moving (m := M i) S g direction (D i) η γ)).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  filter_upwards [rawMoving hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀
      η hη hz hE hc hzc hC₀ a (u+1) T A C hT (by linarith) (by linarith),
    singleBudget (floor_scale hm hd hr hl) hk hdim hc₀ A u hu] with i est budget
  intro m N β R J₀ slots nz nb G K L _ _ _ _ _ _ _ _ _ _
    σ₀ imag himag S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hdv hall left bad hbad hleft den hne hlog hden hsize hfield fw
    g direction model
  let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
  have hindex' : S'.index = m := (congrArg AddSubgroup.index (principalRowMap S)).trans hindex
  obtain ⟨hv,hd,ha⟩ := movingHeight β σ₀.toRingHom h₀ (fun i => σ₀ (h₀ i)) (fun _ => rfl) hb hdv hall
  obtain ⟨den',hne',hlog',hden',hsize'⟩ := budget S' q hq χ hχ ζ hroot (movingDirection β h₀)
    (zero_le_one.trans hb) hb' hd ha left den hne hlog hden hsize
  refine est σ₀ imag himag S hindex q hq χ hχ hqmul hχmul idx U V hDM (fun i => σ₀ (h₀ i))
    hsampled ζ hζ hroot (movingDirection β h₀) hv hB hB' (zero_le_one.trans hb) hb' hU hV hd ha
    left hbad hleft den' hne' hlog' hden' hsize' hfield fw g direction ?_
  intro γ hγ
  exact (model γ hγ).localized (by omega) S' hindex' idx hq hχ

#print axioms modelMoving
end Q484.CompareFull
