import Q484.JointCrystal.CurveBoxBad
import Q484.FourierCut.FamilyMap
import Q484.Upper.BoxPresented
namespace Q484.JointCrystal
open Q484.Upper Q484.Compression
open Q484.Smooth Q484.Readout Q484.Main Q484.FourierCut Q484.Corners Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {α β Ξ K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] [NumberField K]
    {d N k m J J₀ : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

local notation "P₁" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (α → β)
local notation "T₁" => RetainedBox F₁ m J

theorem curveBoxPresented {σ : Type} (S : AddSubgroup ((α → Fin d) → ZMod N))
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (τ : K →+* ℂ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ) (admissible : Ξ → Prop)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → (P₁ ⊕ (α → β)) → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ a, Function.Bijective (qG a))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d)
    (p : Subtype P₀ ≃ Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (R₀ : ℝ) (hx : 2 ≤ R₀) (side L : ℕ)
    (perm : Equiv.Perm (Fin d → ZMod N)) (bad : Finset (Fin d → ZMod N))
    (hc : bad.card * ⌊R₀⌋₊ ^ 40 ≤ 2 * Fintype.card (Fin d → ZMod N))
    (hr : 4 * ⌈R₀⌉₊^3 * Fintype.card (α × β) ≤ ⌈R₀⌉₊^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * ⌈R₀⌉₊^3 * (4*k*L) ≤ side)
    {H b m₁ : ℕ} {K₁ bound δ : ℝ} (hbound : 0 ≤ bound) (hK : 0 ≤ K₁)
    (hm : ((2 * (m₁ : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (α × β) ≤ bound)
    (hδ : (Fintype.card (α × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m₁ : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (α × β) - 1) ≤ δ)
    (hL : L ≤ m₁ ^ 2)
    (hphase : ∀ a (u : Fin d → ℤ) (g : G),
      τ (globalShiftChar (χ a) (qG a) (hqG a) (fun i => (u i : ZMod N)) g : K) =
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g.toAdd))) u)
    (hv : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ K₁)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N g)) Ωᶜ)
    (z : (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : α × β,
      ∃ (P : MvPolynomial σ K) (coeff : G → (Fin d → ℕ) → K),
        Z₀ (l,a) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M) (conjugatePolynomial τ P z) ∧
        ∀ g : G, perm g.toAdd ∉ bad → ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J₀ →
          τ (coeff g k) = holoMultiDeriv (symbolDirections M) k (conjugatePolynomial τ P z)
            (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g.toAdd)) j : ℂ)) / ∏ i, ((k i).factorial : ℂ)) :
    ∀ D : α → Matrix (Fin d) (Fin d) ℂ, (∀ t, D t * M = 1) →
    BoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ
      (letterBlocks P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q) letter admissible χ qG hqG (fun _ => M) D e p
      ⌈R₀⌉₊ side bound δ := by
  intro D hDM
  refine fourierWitness S P₀ τ letter s admissible Z₀ w χ ζ Q qG hqG (fun _ => M) D hDM e p
    hqmul hχ ⌈R₀⌉₊ side (curveBoxBad bad perm).card L (curveBoxBad_budget bad perm hx hc) hr hp hs hb
    hbound hK hm hδ hL (fun g => torsionEquiv d N (perm g.toAdd)) (symbolDirections M)
    (fun a g u => (hphase a u g).symm) (fun _ => symbolDirections_mulVec M) hv
    (curveBoxBad bad perm) le_rfl (Ω := Ω) (η := η) ?_ z ?_
  · exact fun g hg => hpoint _ (mt (curveBoxBad_iff bad perm g).mpr hg)
  · intro l hl f hf a
    obtain ⟨P,coeff,he,hr₀,hjet⟩ := hz l hl f hf a
    exact ⟨P,coeff,he,hr₀,fun g hg => hjet g (mt (curveBoxBad_iff bad perm g).mpr hg)⟩
end Q484.JointCrystal





