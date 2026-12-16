import Q484.CompareFull.RawMoving
import Q484.OneEquation.GraphSamples
namespace Q484.OneEquation
open Q484.CompareFull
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

set_option linter.unusedVariables false in
def ShiftAt (L K : Type) [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K] (k d m : ℕ) [NeZero (m^k)]
    (D : ℝ) (e₁ power : ℕ) (E K₀ C₀ u T A C : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : Fin d → ℂ) : Prop :=
  ∀ target : Prop, (
    let N := m ^ k
    let s := gridS k m
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let W₀ := Fin k × β → JetIndex d J₀
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod N) × W₀) × (Fin slots → Fin N)))
    ∀ [Nonempty β] (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (_ : imag^2 = -1)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h : (Fin k → Fin d) → ℂ) (hdir : globalFullTransform U h = fun x => ∏ r, direction (x r))
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    (hv : ∀ c j, σ₀ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β h)) c j)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 0 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (c₀ : ℕ) (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (bad : ℕ) (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
    let P := allowedLabels β (S' : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ a i j, IdealClears den (single a i j))
    (hsize : ∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalizedLetters D E none power K₀ C₀ S' (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom _ single H n N s) →
    target) → target

theorem shift_count {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z) :
    ∀ᶠ i in atTop,
    ∀ [NeZero (M i ^ k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i^k)))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ)
      (w : Fin d → ℂ),
      S.index = M i → sampledBounds (fun x => ∏ r, w (x r)) (M i) a (M i^k) S →
      ShiftAt L K k d (M i) (D i) e₁ power E K₀ C₀ u T A C S g w →
      ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
        γ ≠ 1 ∧ moving (m := M i) S g w (D i) η γ)).card : ℝ) <
          D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  filter_upwards [rawMoving hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀
    η hη hz hE hc hzc hC₀ a u T A C hT hu huz] with i est
  intro nz L K _ _ _ _ _ _ _ S g w idx hs shift
  refine shift _ ?_
  intro N s β R J₀ J slots₀ P₁ full n W₀ H nb G grp fg dg σ₀ imag himag q hq χ hχ hqmul hχmul slots U V hDM h hdir ζ hζ hroot
      v hv B b hB hB' hb hb' hU hV c₀ hdv hall left bad hbad hleft
      S' P T₁ right single den hne hlog hden hsize hfield fw localize
  have sample : sampledBounds (globalFullTransform U h) (M i) a (M i^k) S := by rw [hdir]; exact hs
  exact @est nz nb G K L grp fg dg _ _ _ _ _ _ _ σ₀ imag himag S idx q hq χ hχ hqmul hχmul slots U V hDM h sample ζ hζ hroot
      v hv B b hB hB' hb hb' hU hV c₀ hdv hall left bad hbad hleft den hne hlog hden hsize hfield fw g w localize

#print axioms shift_count
end Q484.OneEquation
