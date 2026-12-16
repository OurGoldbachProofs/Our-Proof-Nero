import Q484.Criterion.UniformCosetProjections
import Q484.Corners.Change
import Q484.Criterion.RegisterPhase
import Q484.Criterion.FrequencyRegisters
import Q484.Compression.GlobalTangent
import Q484.Compression.AssembleGlobal

noncomputable section
namespace Q484.Upper
open Q484.Criterion Q484.Corners
open scoped Classical
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor Q484.Upper
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {G σ Ξ X D κ W Λ : Type} [AddCommGroup G] [Fintype σ] [DecidableEq σ]
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    [Fintype Λ] [DecidableEq Λ] {n k m J N b : ℕ} [NeZero N]

theorem coordinateSeed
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
    (hu : ∀ j, u j = u j₀)
    (eqv : X ≃ (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N))) :
    let repr := fun d => (cosetRep ((S ⊓ f.range).comap S.subtype) (cosets.symm d)).val
    let residual := fun d => repr d - f (r (repr d))
    ∃ (data : CosetInputs Ξ X D κ W k m J (S ⊔ f.range).index N full q)
      (lab : data.Λ ≃ S),
    data.letter = letter ∧ data.L₀ = L ∧ data.ε = ε ∧
    data.v₀ = (fun _ t => r (lab t).val) ∧
    (∀ t, (lab t).val - f (r (lab t).val) = residual (data.e t).1) ∧
    (∀ j, data.B₀ j = data.B₀ j₀) ∧
    (∀ j y, ‖gridLabelB full data.B₀ j y - gridLabelB full u j y‖ ≤
      ((gridFrequencySet N (S ⊔ f.range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(y i : ℂ)‖) := by
  intro repr residual
  let B : Matrix X X ℂ := 1
  have h : B * B = 1 := by simp [B]
  have hv : ∀ i j, ‖B i j‖ ≤ 1 := by
    intro i j
    simp only [B,Matrix.one_apply]
    split <;> simp
  let C := changeC eqv B B
  let R := changeR eqv B B
  have hrc := change_rc eqv B B B B h h
  have hcr := change_cr eqv B B B B h h
  have hc := changeC_bound eqv B B hv hv
  have hr' := changeR_bound eqv B B hv hv
  let data := uniformCoset S f r hr hm hb label cosets full q hq a u M hw ε hε L hL hlimit
    p₀ j₀ letter (κ := κ) 0 0 0 0 C R hrc hcr _ _ hc hr'
  obtain ⟨_,_,_,_,_,hv₀,he,_,hb₀,hd⟩ :=
    uniformCoset_projections S f r hr hm hb label cosets full q hq a u M hw ε hε L hL hlimit
      p₀ j₀ letter (κ := κ) 0 0 0 0 C R hrc hcr _ _ hc hr' hu
  exact ⟨data,label,rfl,rfl,rfl,hv₀,he,hb₀,hd⟩

end Q484.Upper
