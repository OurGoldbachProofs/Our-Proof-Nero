import Q484.Criterion.UniformCoset
import Q484.Criterion.RegisterPhase
import Q484.Criterion.FrequencyRegisters
import Q484.Compression.GlobalTangent
import Q484.Compression.AssembleGlobal

noncomputable section
namespace Q484.Criterion
open scoped Classical
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor Q484.Upper
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {G σ Ξ X D κ W Λ : Type} [AddCommGroup G] [Fintype σ] [DecidableEq σ]
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    [Fintype Λ] [DecidableEq Λ] {n k m J N b : ℕ} [NeZero N]

theorem uniformCoset_projections
    (S : AddSubgroup G) (f : (Fin n → ZMod N) →+ G) (r : G →+ (Fin n → ZMod N))
    (hr : Function.LeftInverse r f) (hm : S.index = m) (hb : FrequencyBudget S f.range b)
    (label : Λ ≃ S) (cosets : (S ⧸ ((S ⊓ f.range).comap S.subtype)) ≃ D)
    (full : Finset σ) (q : Fin n → ℕ) [∀ i, NeZero (N * q i)] (hq : ∀ i, 0 < q i)
    (a : Fin n) (u : ↥full → Fin n → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows (S ⊔ f.range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (S ⊔ f.range).index q a,
      ‖gridLabelB full u j x‖ + ((gridFrequencySet N (S ⊔ f.range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥full → D) × (W × (Fin k → Fin N))) (j₀ : ↥full)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (x : Ξ → Finset (Fin k) → (Fin k → Fin N) → W → κ → ℤ)
    (Δ : W → κ → ↥full → Fin n → ℤ) (proper : W → κ → σ → ℂ) (scalar : W → κ → (↥full → D) → ℂ)
    (C : Matrix X (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) ℂ)
    (R : Matrix (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) X ℂ)
    (hrc : R * C = 1) (hcr : C * R = 1) (a₁ b₁ : ℝ)
    (hc₁ : ∀ i j, ‖C i j‖ ≤ a₁) (hr₁ : ∀ i j, ‖R i j‖ ≤ b₁)
    (hu : ∀ j, u j = u j₀) :
    let data := uniformCoset S f r hr hm hb label cosets full q hq a u M hw ε hε L hL
      hlimit p₀ j₀ letter x Δ proper scalar C R hrc hcr a₁ b₁ hc₁ hr₁
    let eD := registerCosets S f r hr
    let repr := fun d => (cosetRep ((S ⊓ f.range).comap S.subtype) (cosets.symm d)).val
    let residual := fun d => repr d - f (r (repr d))
    data.Λ = Λ ∧ data.H = S.comap f ∧
    data.e = label.trans (eD.trans (cosets.prodCongr (Equiv.refl _))) ∧
    data.C = C ∧ data.R = R ∧
    data.v₀ = (fun _ t => r (label t).val) ∧
    (∀ t : Λ, (label t).val - f (r (label t).val) = residual (data.e t).1) ∧
    (∀ (l : ↥full → Λ) (δ : ↥full → Fin n → ℤ) (j : ↥full),
      Complex.exp (gridLabelA full data.v₀ j (l j) (δ j)) =
        ZMod.stdAddChar (∑ g, (δ j g : ZMod N) * r (label (l j)).val g)) ∧
    (∀ j, data.B₀ j = data.B₀ j₀) ∧
    (∀ j y, ‖gridLabelB full data.B₀ j y - gridLabelB full u j y‖ ≤
      ((gridFrequencySet N (S ⊔ f.range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(y i : ℂ)‖) := by
  intro data eD repr residual
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl, ?_⟩
  · intro t
    change (label t).val - f (r (label t).val) = residual (cosets (eD (label t)).1)
    simp only [residual, repr, Equiv.symm_apply_apply]
    exact (registerCosets_spec S f r hr (label t)).2
  · exact registerPhase full S r label
  · have hsize : Nat.card (Fin n → ZMod N) = N ^ Fintype.card (Fin n) := by
      rw [Fintype.card_fin, grid_card]
    intro j y
    change ‖gridLabelB full data.B₀ j₀ y - tangentPairing (u j) y‖ ≤ _
    rw [hu j]
    exact (global_tangent full (S.comap f) q hq hsize
      (frequencyRegisters S f r hr hm hb).2.1 a u M hw ε hε).choose_spec.1 j₀ y

theorem uniformCoset_latticeBound {ι : Type} (full : Finset σ) (j₀ : ↥full)
    (A : Matrix ι (Fin n) ℤ) (B₀ u : ↥full → Fin n → ℂ) (cost H : ℝ)
    (herr : ∀ j y, ‖gridLabelB full B₀ j y - gridLabelB full u j y‖ ≤
      cost * ∑ i, ‖(y i : ℂ)‖)
    (hbudget : ∀ g, ‖∑ i, (A g i : ℂ) * u j₀ i‖ +
      cost * ∑ i, ‖(A g i : ℂ)‖ ≤ H) :
    ∀ g, ‖∑ i, (A g i : ℂ) * B₀ j₀ i‖ ≤ H := by
  intro g
  have he := herr j₀ (A g)
  change ‖gridLabelB full B₀ j₀ (A g)‖ ≤ H
  have hb : ‖gridLabelB full u j₀ (A g)‖ +
      cost * ∑ i, ‖(A g i : ℂ)‖ ≤ H := hbudget g
  exact (norm_le_norm_sub_add (gridLabelB full B₀ j₀ (A g))
    (gridLabelB full u j₀ (A g))).trans ((add_le_add he le_rfl).trans
      ((add_comm _ _).le.trans hb))

end Q484.Criterion
