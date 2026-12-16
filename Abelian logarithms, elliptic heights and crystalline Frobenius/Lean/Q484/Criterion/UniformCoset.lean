import Q484.Criterion.CosetRemainder
import Q484.Compression.GlobalTangent
import Q484.Compression.AssembleCoset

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

def uniformCoset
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
    (hc₁ : ∀ i j, ‖C i j‖ ≤ a₁) (hr₁ : ∀ i j, ‖R i j‖ ≤ b₁) :
    CosetInputs Ξ X D κ W k m J (S ⊔ f.range).index N full q := by
  have hsize : Nat.card (Fin n → ZMod N) = N ^ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, grid_card]
  have h := frequencyRegisters S f r hr hm hb
  let T := (S ⊓ f.range).comap S.subtype
  let e := registerCosets S f r hr
  have htan := global_tangent full (S.comap f) q hq hsize h.2.1 a u M hw ε hε
  exact {
    Λ := Λ
    H := S.comap f
    e := label.trans (e.trans (cosets.prodCongr (Equiv.refl _)))
    p₀ := p₀
    j₀ := j₀
    letter := letter
    x := x
    v₀ := fun _ t => r (label t).val
    B₀ := fun _ => htan.choose j₀
    rep := fun _ d => r (cosetRep T (cosets.symm d)).val
    he := by
      intro j t
      change r (label t).val =
        r (cosetRep T (cosets.symm (cosets (e (label t)).1))).val + (e (label t)).2.val
      rw [cosets.symm_apply_apply]
      exact (registerCosets_spec S f r hr (label t)).1
    Δ := Δ
    proper := proper
    scalar := scalar
    hq := hq
    hsize := hsize
    hm := h.2.1
    base := fun _ => distinctTileBase q a
    L₀ := L
    ε := ε
    hL := hL
    hε := hε
    hbnd := fun _ => htan.choose_spec.2.1 L hlimit j₀
    hgap := fun _ => htan.choose_spec.2.2.1 j₀
    C := C
    R := R
    hrc := hrc
    hcr := hcr
    a₁ := a₁
    b₁ := b₁
    hc₁ := hc₁
    hr₁ := hr₁ }

end Q484.Criterion
