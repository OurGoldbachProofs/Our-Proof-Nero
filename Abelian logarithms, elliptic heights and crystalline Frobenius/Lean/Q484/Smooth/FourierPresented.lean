import Q484.Smooth.FourierLetterAction
import Q484.Smooth.FourierSingle
import Q484.Readout.RowOrbitBound
namespace Q484.Smooth
open Q484.Upper Q484.Compression Q484.Corners Q484.Arch
open Q484.Readout Q484.FourierCut Matrix
open scoped Classical
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {α β Ξ G K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {d N k m J J₀ : ℕ} [NeZero N]
local notation "P₁" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (α → β)
local notation "T₁" => RetainedBox F₁ m J

theorem fourierPresented {σ : Type} (S : AddSubgroup ((α → Fin d) → ZMod N))
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (τ : K →+* ℂ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ) (admissible : Ξ → Prop)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → (P₁ ⊕ (α → β)) → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ a, Function.Bijective (qG a))
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ t, D t * M t = 1)
    (e : Fin k ≃ α × β × Fin d)
    (p : Subtype P₀ ≃ Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (r side bad L : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * r^3 * (4*k*L) ≤ side)
    {H b m₁ : ℕ} {K₁ bound δ : ℝ} (hbound : 0 ≤ bound) (hK : 0 ≤ K₁)
    (hm : ((2 * (m₁ : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (α × β) ≤ bound)
    (hδ : (Fintype.card (α × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m₁ : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (α × β) - 1) ≤ δ)
    (hL : L ≤ m₁ ^ 2) (x : G → Fin d → Fin N) (v : Fin d → Fin d → ℂ)
    (hphase : ∀ a g (u : Fin d → ℤ), realPhase (Q484.FourierCut.gridPoint (x g)) u =
      τ (globalShiftChar (χ a) (qG a) (hqG a) (fun i => (u i : ZMod N)) g : K))
    (hsymbol : ∀ a (u : Fin d → ℤ), complexSymbol v axisFrequency u =
      M a *ᵥ (fun i => (u i : ℂ)))
    (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K₁)
    (badSet : Finset G) (hbadSet : badSet.card ≤ bad)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ g ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (x g)) Ωᶜ)
    (imag : K) (bits deg : ℕ) (rad : G → (K →+* ℂ) → ℝ)
    (chart : G → (K →+* ℂ) → (Fin d → ℂ) → σ → ℂ) (A : ℝ)
    (z : (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : α × β,
      jetPresentationBound (jetIndices d J₀) (globalJetOrder G d J₀) 1 imag bits deg rad chart
        (Z₀ (l,a)) A)
    (hret : ∀ P : MvPolynomial σ K, P.totalDegree ≤ deg →
      (∀ (ψ : K →+* ℂ) j, ‖ψ (P.coeff j)‖ ≤ A) →
      retainedJets Ω η L H b J₀ v (conjugatePolynomial τ P z))
    (hjet : ∀ (P : MvPolynomial σ K) (a : G → (Fin d → ℕ) → K),
      (∀ g (ψ : K →+* ℂ) (y : Fin d → ℂ), (∀ j, ‖y j‖ = 1) →
        HasSum (fun k => ψ (a g k) * (rad g ψ : ℂ) ^ (∑ i, k i) * ∏ i, y i ^ k i)
          (MvPolynomial.eval (chart g ψ y) (MvPolynomial.map ψ P))) →
      ∀ g ∉ badSet, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J₀ →
        τ (a g k) = holoMultiDeriv v k (conjugatePolynomial τ P z)
          (fun j => (Q484.FourierCut.gridPoint (x g) j : ℂ)) / ∏ i, ((k i).factorial : ℂ)) :
    BoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ
      (letterBlocks P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q) letter admissible χ qG hqG M D e p
      r side bound δ := by
  refine fourierLetterAction S P₀ τ letter s admissible Z₀ w χ ζ Q qG hqG M D hDM e p
    hqmul hχ r side bad L hbad hr hp hs hb hbound hm (B :=
      ((2 * (m₁ : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀) (ε := (1/2:ℝ)^b)
    (by positivity) (by positivity) hδ ?_
  intro l hl f hf a
  obtain ⟨coeff,P,he,hd,ha,_,hseries⟩ := hz l hl f hf a
  rw [he]
  exact fourierSingle τ (χ a) (qG a) (hqG a) (M a.1) x v (hphase a) (hsymbol a.1)
    hK hv hL badSet hbadSet coeff _ (hret P hd ha) hpoint (hjet P coeff hseries)

end Q484.Smooth

