import Q484.PositiveSection.LetterPassiveInstalled
import Q484.PositiveSection.LetterTensorDecay
import Q484.Stopping.TargetPhysicalSplit
import Q484.Stopping.TargetEdgeScale19
import Q484.Upper.TargetJetSize
namespace Q484.PositiveSection
open Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped Classical NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem letterPhysicalInstalled {seq aux : ℕ → ℕ} (scale : PaperScale seq aux) {k d d₀ : ℕ}
    (hk : 2 ≤ k) (hd : 0 < d) (hd₀ : k+75 ≤ d₀) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ a in atTop, let m₀ := seq a
    let β := Fin ⌈X m₀ ^ 3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ (aux a) * R^((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(cutoff/4)
    let δ := (1/2:ℝ)^(cutoff/8)
    let z := (2:ℝ)^((m₀:ℝ)*R^(k+70))
    ∀ {κ G K : Type} [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {m r : ℕ} [NeZero N]
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d)


    (τ : K →+* ℂ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) (hm : 0 < m)
    {B₀ : ℝ} {bad : ℕ}
    (hb : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
    (hB₀ : 1 ≤ B₀) (hbound : B₀+1 ≤ (2:ℝ)^((m₀:ℝ)*R^(d₀-4)))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    {I : Type} (active : I → Fin m),
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    Fintype.card X ≤ 2^(auxU k m₀/2) →
    0 < Fintype.card X →
    ∀ Z : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K,
    (∀ t (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      let Z₀ := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx
        (activeShift (activeEmbedding idx (targetGridKey e coord (active t))) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ B₀) ∧
      ∃ T : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K,
       Z t (.inl z) = globalBlocks (fun _ : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalShiftJointField (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) T) ∧
       ∀ a, ∃ L E' : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (T a).map τ = Z₀ a + L + E' ∧ L.rank ≤ bad * (jetIndices d J).card ∧
          ∀ i j, ‖E' i j‖ ≤ ε) →
    (∀ t (s : Finset (Fin k)), let a := -((-1:ℤ)^(k-s.card))
      Z t (.inr s) = globalBlocks (fun y : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) =>
        globalJet (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ (ζ ^ a) q y.val)) →
    ∃ bound : ℝ, 1 ≤ bound ∧ bound+1 ≤ (2:ℝ)^((m₀:ℝ)*R^(d₀-1)) ∧
    (∀ t l, boundedLetter m₀ l → ∀ i j, ‖ideal t l i j‖ ≤ bound) ∧
    ∃ r₂ : ℕ, (r₂:ℝ) * R^19 ≤ Fintype.card X * (1:ℝ) ∧
      ∀ t l, boundedLetter m₀ l → ∃ L' E' : Matrix X X ℂ,
        (Z t l).map τ = ideal t l + L' + E' ∧ L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ := by
  have hk' : 0 < k := by omega
  filter_upwards [letterPassiveInstalled scale hk' hd hd₀ hB, target_passive scale hk' d hB,
    scale.m_top.eventually (targetJetSize19 k d), target_edge_scale19 scale hk, target_rows scale hk',
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    scale.m_top.eventually (letterTensorDecay (d₀ := d₀) (by omega))] with a hp hr hj hedge hn hx herr
  intro m₀ β R J N L cutoff ε δ κ G K _ _ _ _ _ _ _ m r _ M h e S coord idx τ v hv ζ hζ q hq χ hχ
    D hDM hM hD hJ P₁ Y₁ _ _ _ H₁ orb row col hdv hall hz hm B₀ bad hb hB₀ hbound hqmul hχmul
    I active W fr rows E₀ E₁ U V u X ideal hdim hpos Z hl hright
  obtain ⟨h₁,h₂,h₃⟩ := hp M h e S coord idx τ v hv ζ hζ q hq χ hχ D hDM hM hD hJ
    orb row col hdv hall hz active hdim
  refine ⟨_,h₁,h₂,fun t l _ => h₃ t l,?_⟩
  obtain ⟨r₂,hr₂,hs⟩ := target_physical_split M h e S coord idx τ hd m₀ L J v hv ζ hζ q hq χ hχ
    D hDM hB hM hD (sq_nonneg R) hr.1 hJ orb row col hdv hall hz hm hx hb hn hk' hedge
    (zero_le_one.trans hB₀) (show 0 ≤ ε by unfold ε; positivity)
    (herr (aux a) B₀ hB₀ hbound _ hn) hqmul hχmul (show 0 ≤ δ by unfold δ; positivity)
    (hj.2 _) active Z hl hright
  refine ⟨r₂,?_,hs⟩
  have hR : 8 ≤ R := hx
  have hRp : 0 < R := by linarith
  have hp' : 0 < (Fintype.card X:ℝ) := by exact_mod_cast hpos
  have ratio : (r₂:ℝ) / Fintype.card X ≤ 1 / R^19 := by
    rw [one_div]
    exact hr₂
  simpa only [mul_one, one_mul] using (div_le_div_iff₀ hp' (pow_pos hRp 19)).mp ratio

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterPhysicalInstalled
