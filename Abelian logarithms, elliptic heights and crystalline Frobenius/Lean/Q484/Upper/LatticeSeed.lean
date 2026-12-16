import Q484.Upper.CoordinateSeed
import Q484.Criterion.ColumnRange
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

theorem latticeSeed {ι : Type} [Fintype ι]
    (S : AddSubgroup (ι → ZMod N)) (A : Matrix ι (Fin n) ℤ) (D₀ : Matrix (Fin n) ι ℤ)
    (hr : Function.LeftInverse (ColumnMap N D₀) (ColumnMap N A))
    (hm : S.index = m) (hb : FrequencyBudget S (ColumnMap N A).range b)

    (label : Λ ≃ S) (cosets : (S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)) ≃ D)
    (full : Finset σ) (q : Fin n → ℕ) [∀ i, NeZero (N * q i)] (hq : ∀ i, 0 < q i)
    (a : Fin n) (u : ↥full → Fin n → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows (S ⊔ (ColumnMap N A).range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (S ⊔ (ColumnMap N A).range).index q a,
      ‖gridLabelB full u j x‖ + ((gridFrequencySet N (S ⊔ (ColumnMap N A).range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥full → D) × (W × (Fin k → Fin N))) (j₀ : ↥full)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (target : ι → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖target g - ∑ i, (A g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A).range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(A g i : ℂ)‖ ≤ δ)
    (hH : ∀ g, ‖target g‖ + δ ≤ H)
    (eqv : X ≃ (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N))) :
    ∃ (data : CosetInputs Ξ X D κ W k m J (S ⊔ (ColumnMap N A).range).index N full q)
      (lab : data.Λ ≃ S) (res : D → ι → ZMod N) (h : Fin n → ℂ),
    data.letter = letter ∧ data.L₀ = L ∧ data.ε = ε ∧
    data.v₀ = (fun _ t => ColumnMap N D₀ (lab t).val) ∧
    (∀ t, (lab t).val - ColumnMap N A (ColumnMap N D₀ (lab t).val) = res (data.e t).1) ∧
    (∀ j, data.B₀ j = h) ∧ (∀ g, ‖∑ i, (A g i : ℂ) * h i‖ ≤ H) ∧
    (∀ g, ‖target g - ∑ i, (A g i : ℂ) * h i‖ ≤ δ) := by
  obtain ⟨data,lab,hl,hL₀,hε₀,hv,he,hb₀,hpert⟩ :=
    coordinateSeed (κ := κ) S (ColumnMap N A) (ColumnMap N D₀) hr hm hb label cosets full q hq
      a u M hw ε hε L hL hlimit p₀ j₀ letter hu eqv
  let h := data.B₀ j₀
  have hh : ∀ g, ‖target g - ∑ i, (A g i : ℂ) * h i‖ ≤ δ := by
    intro g
    let y := ∑ i, (A g i : ℂ) * u j₀ i
    let z := ∑ i, (A g i : ℂ) * h i
    have hb' := hpert j₀ (A g)
    change ‖z - y‖ ≤ _ at hb'
    rw [norm_sub_rev] at hb'
    have tri := dist_triangle (target g) y z
    simp only [dist_eq_norm] at tri
    exact tri.trans ((add_le_add le_rfl hb').trans (hcost g))
  let repr := fun d => (cosetRep ((S ⊓ (ColumnMap N A).range).comap S.subtype) (cosets.symm d)).val
  let res := fun d => repr d - ColumnMap N A (ColumnMap N D₀ (repr d))
  refine ⟨data,lab,res,h,hl,hL₀,hε₀,hv,he,hb₀,?_,hh⟩
  intro g
  have hg := hh g
  rw [norm_sub_rev] at hg
  exact (norm_le_norm_sub_add _ (target g)).trans ((add_le_add hg le_rfl).trans
    ((add_comm _ _).le.trans (hH g)))

end Q484.Upper


