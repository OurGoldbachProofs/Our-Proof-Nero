import Q484.CompareFull.PrincipalTransport
import Q484.CompareFull.PrincipalInverse
import Q484.CompareFull.ExpandAlphabet

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners Q484.Upper Q484.PositiveSection
open scoped Classical NumberField
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {β κ G K : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {N d k m r : ℕ} [NeZero N]



variable (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d)






theorem principalInstall (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB' : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)

    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hz : ζ ^ N = 1) (hm : 0 < m)
    {x B₀ ε δ C : ℝ} {bad : ℕ} (hx : 8 ≤ x)
    (hc : 2^22*C ≤ x) (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hn : Fintype.card (Fin k × β) ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m₀) ≤ N)
    (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k × β):ℝ) * ε * (B₀+ε)^(Fintype.card (Fin k × β)-1) ≤ δ)
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hδ₀ : 0 ≤ δ)
    (hbig : 4*⌈x⌉₊^19*Fintype.card (Fin k × β)*d*(L + ((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)) ≤ J)
    {z : ℝ} (hz₁ : 1 ≤ z)
    (hcost : ∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) * simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z)
    (hmask : let T := L+((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)
      (T:ℝ)*(1+(Fintype.card ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)*bound))^T ≤ z)
    {I : Type} (active : I → Fin m)
    (left : Fin k × β → BoundedFrequency d m₀ → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (hleft : ∀ r u, ∃ A E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (left r u).map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (hshift : ∀ t (w : Fin k → ℤ), (∀ a, (w a).natAbs ≤ m₀) →
      let Z₀ := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx
        (activeShift (activeEmbedding idx (targetGridKey e coord (active t))) w)
      ∀ a i j, ‖Z₀ a i j‖ ≤ B₀) :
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
    let ideal := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    let P := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let F₁ := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
    let T := RetainedBox F₁ m₀ L
    let pick := fun t => targetGridKey e coord (active t)
    let right := jetRight χ q F₁ L J v ζ P m₀
    let Z := rawLetters T (Subtype P) idx pick left right
    let A := fun t => globalPassiveCore (fr (active t)) row col U
    let A' := fun t => (globalPassiveCore (fr (active t)) row col V.transpose).transpose
    let dim := (Fintype.card (T × (Subtype P) × (Fin k × β → JetIndex d J × G)) : ℝ)
    ((∀ t, A t * A' t = 1) ∧ (∀ t, A' t * A t = 1)) ∧
    (∀ t l, boundedLetter m₀ l → ∀ i j, ‖ideal t l i j‖ ≤ max z (dim*((dim*(z*z))*z))) ∧
    (∃ r₂ : ℕ, (r₂:ℝ) / Fintype.card X ≤ (x^18)⁻¹ ∧
      ∀ t l, boundedLetter m₀ l → ∃ L' E' : Matrix X X ℂ,
        (Z (t,l)).map τ = ideal t l + L' + E' ∧ L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ) ∧
    (∀ t l, boundedLetter m₀ l →
      (rawExpansion (m := m₀) idx pick t (t,l)).length ≤ k ∧
      Z (t,l) = ((rawExpansion (m := m₀) idx pick t (t,l)).map
        (singleLetters T (Subtype P) left right)).prod) := by
  intro W fr rows E₀ E₁ U V u X ideal P F₁ T pick right Z A A' dim
  refine ⟨principalInverse τ J χ hχ M D q hDM (fun t => fr (active t)) row col, ?_, ?_,
    expandAlphabet T (Subtype P) idx pick left right hk⟩
  · intro t l _ i j
    exact principalBoth M h e S coord idx (active t) τ hd m₀ L J v hv ζ hζ q hq χ hχ D hDM
      hB' hM hD hH hr hJ orb row col hbnd hdv hall hz hz₁ hcost hmask l i j
  · obtain ⟨r₂,hr₂,hsplit⟩ := principalSplit M h e S coord idx τ hd m₀ L J v hv ζ hζ q hq χ hχ D hDM
      hB' hM hD hH hr hJ orb row col hbnd hdv hall hz hm hx hc hb hn hk hedge hB hε hδ hqmul
      hχmul hδ₀ hbig active (fun t l => Z (t,l))
      (fun t w hw => ⟨hshift t w hw, jointFactorsSplit T (Subtype P) idx pick left right τ χ q hq
        (fun a => M a.1) hχ hqmul hχmul hε hleft t w hw⟩) (fun _ _ => rfl)
    refine ⟨r₂,hr₂.trans ?_,hsplit⟩
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos (by linarith : 0 < x) 18)
      (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 18 ≤ 19))

#print axioms principalInstall
end Q484.CompareFull
