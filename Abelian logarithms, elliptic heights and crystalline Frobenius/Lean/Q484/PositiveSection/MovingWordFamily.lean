import Q484.PositiveSection.MovingFamilyJoint
import Q484.PositiveSection.MovingFamilyMass
import Q484.Upper.PolyFamilyMerge
import Q484.Criterion.FactorMass
import Q484.Local.EnvelopeIdeal
namespace Q484.PositiveSection
open Q484.Upper Q484.Local NumberField MvPolynomial
set_option maxHeartbeats 1800000

theorem movingWordFamily {P Ξ R Y D A K V : Type} [Fintype R] [Nonempty R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field K] [NumberField K] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : P → Ξ × R → Matrix D D (MvPolynomial V K))
    (mask : Ξ → Matrix Y Y (MvPolynomial V K)) (n degree : ℕ) {B₀ H₀ B₁ H₁ : ℝ}
    (hd : ∀ v u i j, (U v u i j).totalDegree ≤ degree)
    (a : InfinitePlace K → ℝ)
    (hA : ∀ (τ : InfinitePlace K) v u i j e, ‖τ.embedding ((U v u i j).coeff e)‖ ≤ a τ)
    (hmax : ∀ τ, a τ ≤ B₀)
    (henv : jointEnvelope (fun z => ∃ v u i j e, (U v u i j).coeff e = z) H₀)
    (hm : jointEnvelope (fun z => ∃ l i j e, (mask l i j).coeff e = z) H₁)
    (hM : ∀ (τ : K →+* ℂ) l i j e, ‖τ ((mask l i j).coeff e)‖ ≤ B₁)
    (hdm : ∀ l i j, (mask l i j).totalDegree ≤ degree) :
    let B := max 1 (max B₀ B₁)
    let H := H₀ + H₁
    let terms := fun v => fusedLetter left key row (U v) mask
    let mass := max 1 (Fintype.card Y : ℝ) *
      (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V *
      max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R)
    let deg := n * (Fintype.card R * degree)
    jointEnvelope (fun z => ∃ v : P, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (terms v)).prod i j).coeff e = z)
      (n * ((max 1 (Fintype.card R) : ℕ) *
        (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card Y : ℝ) *
          (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V))) ∧
    ∀ v (L : List Ξ), L.length ≤ n → ∀ i j,
      let p := (L.map (terms v)).prod i j
      p.totalDegree ≤ deg ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        ((deg:ℝ)+1)^Fintype.card V * mass^n := by
  intro B H terms mass deg
  constructor
  · refine movingFamilyJoint left key row U mask n (degree := degree) (H := H)
      (fun v l _ r => hd v (l,r))
      (fun l _ i j => (hdm l i j).trans (Nat.le_mul_of_pos_left degree Fintype.card_pos)) ?_
    refine (henv.merge hm).mono ?_ le_rfl
    rintro z (⟨v,l,_,r,i,j,e,h⟩ | ⟨l,_,i,j,e,h⟩)
    · exact Or.inl ⟨v,(l,r),i,j,e,h⟩
    · exact Or.inr ⟨l,i,j,e,h⟩
  exact movingFamilyMass left key row U mask n degree (B := B) (le_max_left _ _)
    (fun v l _ r => hd v (l,r)) (fun l _ => hdm l)
    (fun τ v l _ r i j e => (Q484.Criterion.factorCoeffBound U a B₀ hA hmax τ v (l,r) i j e).trans
      ((le_max_left _ B₁).trans (le_max_right _ _)))
    (fun τ l _ i j e => (hM τ.toRingHom l i j e).trans
      ((le_max_right B₀ _).trans (le_max_right _ _)))

#print axioms movingWordFamily
end Q484.PositiveSection
