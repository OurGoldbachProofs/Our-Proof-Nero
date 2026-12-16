import Q484.CompareFull.ConditionedMoving
import Q484.CompareFull.InstallBudget
import Q484.CompareFull.InstallDimension
import Q484.CompareFull.PrincipalInstall
import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.PrincipalRow
import Q484.CompareFull.AlphabetLocalized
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
theorem rawMoving {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    let m := M i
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
    ∀ [NeZero N] [Nonempty β],
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod N) × W₀) × (Fin slots → Fin N)))
    ∀ {G K L : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
    [Fintype (K ≃ₐ[L] K)] (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h : (Fin k → Fin d) → ℂ) (hsampled : sampledBounds (globalFullTransform U h) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    (hv : ∀ c j, σ₀ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β h)) c j)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 0 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    {c₀ : ℕ} (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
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
    (fw : Q484.Local.complexBallApproximation K)
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalizedLetters (D i) E none power K₀ C₀ S' (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom _ single H n N s) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ moving (m := M i) S g direction (D i) η γ)).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [conditionedMoving hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀
      η hη hz hE hc hzc hC₀ a u 46 1 T (by norm_num; exact hT) hu huz,
    installDimension scale hk hdim, principalInstallBudget scale hk hdim C,
    principalNorm scale hk' d A, principalBig scale k d] with i est dims bud norms big
  intro m N s β R J₀ J slots P₁ full n W₀ nz nb H G K L _ _ _ _ _ _ _ _ _ _
    σ₀ imag himag S hindex q hq χ hχ hqmul hχmul idx U V hDM h hsampled ζ hζ hroot
    v hv B b hB hB' hb hb' hU hV c₀ hdv hall left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize hfield fw g direction localize
  obtain ⟨hH,hn,hcard,hwidth,hmult,⟨row⟩,⟨col⟩,⟨coord⟩,hpos,hdimeq⟩ := dims S q hindex hq
  obtain ⟨hx,hc',hn',hedge,hregs,hm',hmax,h45,h46⟩ := bud
  obtain ⟨hH',hz₁,hJ,hr',hshift,hshiftExp,hcost,hmask,hcost'⟩ := norms hB hB' hb hb'
  let f := Equiv.refl (Fin k → Fin d)
  let orb := orbitEquiv full m J (Multiplicative S)
  let active : Fin (n*s) × Bool → Fin n := gridActive
  let pick := fun t => targetGridKey f coord (active t)
  let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  let rows := multiJointRows T₁ (Fin k × β) G d J₀
  let e := ((Equiv.refl (Subtype P)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels f S β) orb row)
  let Z := rawLetters T₁ (Subtype P) idx pick left right
  let ε := (2:ℝ)^(-((m:ℝ)*R^T))
  let Z₀ := (2:ℝ)^((m:ℝ)*R^45)
  let regs := Fintype.card (Fin k × β)
  let δ := (regs:ℝ)*ε*(Z₀+ε)^(regs-1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hZ₀ : 0 ≤ Z₀ := zero_le_one.trans hz₁
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨⟨huv,hvu⟩,hP,⟨r,hrank,hsplit⟩,hexpand⟩ :=
    principalInstall U h f S coord idx σ₀.toRingHom hdim m J J₀ v hv ζ hζ q hq χ hχ V hDM
      hB hU hV hH' hr' hJ orb row col hb hdv hall hroot hn hx hc' hbad hn' hk' hedge hZ₀ hε
      (le_refl δ) hqmul hχmul hδ big hz₁ hcost hmask active left hleft
      (fun t w hw => principalShiftNorm σ₀.toRingHom J₀ χ q hq (fun a => U a.1) idx
        (activeEmbedding idx (pick t)) w hw (fun a => hU a.1) hB hH' hshift hshiftExp)
  have hdim' := hmax _ hcard
  rw [← hdimeq] at hdim'
  have upper := (hcost' _ (Nat.cast_nonneg _) hdim').trans_eq h46
  refine est W S coord (globalFullTransform U h) hsampled col e (targetGridEmbedding f coord)
    (fun _ => globalBothRest U h S) (fun t => uniformGridOffset f coord idx (active t) J₀)
    _ _ huv hvu σ₀ imag himag r regs Z₀ _ hZ₀ (hz₁.trans (le_max_left _ _)) hregs h45 upper
    Z Prod.mk hH hcard hwidth den hne hlog single (rawExpansion idx pick) hden hsize hexpand
    hmult hpos hrank hP hsplit hfield fw g direction ?_
  intro γ hγ
  have heq : S' = S := principalRowMap S
  exact Eq.mp (congrArg (fun Q => LocalizedLetters (D i) E none power K₀ C₀ Q (g γ)
    (fun a => ∏ r, direction (a r)) (orbitEmbedding σ₀ γ).toRingHom _ single H n N s) heq)
    (localize γ hγ)

#print axioms rawMoving
end Q484.CompareFull
