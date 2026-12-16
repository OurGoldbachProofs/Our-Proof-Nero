import Q484.Upper.LatticeSeed
import Q484.Compression.AssembleBox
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

def frequencyBox {d₀ : ℕ} {full : Finset σ} {q : Fin n → ℕ} [∀ i, NeZero (N * q i)]
    (data : CosetInputs Ξ X D κ W k m J d₀ N full q)
    (letter : Ξ → Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ ⊕ Finset (Fin k)) :
    BoxInputs Ξ X D κ W k m J d₀ N full q where
  Λ := data.Λ
  finΛ := data.finΛ
  decΛ := data.decΛ
  H := data.H
  finH := data.finH
  e := data.e
  p₀ := data.p₀
  j₀ := data.j₀
  letter := letter
  x := data.x
  v₀ := data.v₀
  B₀ := data.B₀
  rep := data.rep
  he := data.he
  Δ := data.Δ
  proper := data.proper
  scalar := data.scalar
  hq := data.hq
  hsize := data.hsize
  hm := data.hm
  base := data.base
  L₀ := data.L₀
  ε := data.ε
  hL := data.hL
  hε := data.hε
  hbnd := data.hbnd
  hgap := data.hgap
  C := data.C
  R := data.R
  hrc := data.hrc
  hcr := data.hcr
  a₁ := data.a₁
  b₁ := data.b₁
  hc₁ := data.hc₁
  hr₁ := data.hr₁

theorem boxSeed {ι : Type} [Fintype ι]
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
    (letter : Ξ → Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (target : ι → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖target g - ∑ i, (A g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A).range).index q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(A g i : ℂ)‖ ≤ δ)
    (hH : ∀ g, ‖target g‖ + δ ≤ H)
    (eqv : X ≃ (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N))) :
    ∃ (data : BoxInputs Ξ X D κ W k m J (S ⊔ (ColumnMap N A).range).index N full q)
      (lab : data.Λ ≃ S) (res : D → ι → ZMod N) (h : Fin n → ℂ),
    data.letter = letter ∧ data.L₀ = L ∧ data.ε = ε ∧
    data.v₀ = (fun _ t => ColumnMap N D₀ (lab t).val) ∧
    (∀ t, (lab t).val - ColumnMap N A (ColumnMap N D₀ (lab t).val) = res (data.e t).1) ∧
    (∀ j, data.B₀ j = h) ∧ (∀ g, ‖∑ i, (A g i : ℂ) * h i‖ ≤ H) ∧
    (∀ g, ‖target g - ∑ i, (A g i : ℂ) * h i‖ ≤ δ) := by
  obtain ⟨data,lab,res,h,_,hL₀,hε₀,hv,he,hb₀,hbound,happrox⟩ :=
    latticeSeed (κ := κ) S A D₀ hr hm hb label cosets full q hq a u M hw ε hε L hL
      hlimit p₀ j₀ (fun _ : Ξ => Sum.inr ∅) hu target H δ hcost hH eqv
  exact ⟨frequencyBox data letter,lab,res,h,rfl,hL₀,hε₀,hv,he,hb₀,hbound,happrox⟩

end Q484.Upper
