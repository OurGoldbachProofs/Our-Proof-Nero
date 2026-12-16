import Q484.PositiveSection.LetterGoodFiniteJoint
import Q484.Local.GoodRowFamily

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField

set_option maxHeartbeats 1400000 in
theorem letterGoodFiniteIdeal {K F I D S : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    (raw : S → Matrix (I × D) (I × D) F) (bad : FinitePlace F → Finset I)
    (src : S → I → D → FullGrid (Fin n) N)
    (den : FullGrid (Fin n) N → Ideal (𝓞 F))
    (hden : ∀ x, maximalRow C Q label x (den x))
    {bits d a b₀ J e : ℕ} (hb : 0 < b₀)
    (clear : ∀ u i k r, IdealClears (letterIdeal (den (src u i k)) bits d a b₀ J)
      (raw u (i,k) (i,r)))
    (f : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ) (B H : ℝ)
    (hf : ∀ v, 0 ≤ f v) (hB : 0 ≤ B) (hcost : ∀ q, coefficientCost q f aa ≤ H)
    (hscale : ((p : ℝ)^e)^d * ((((p : ℝ)^e)^a * b₀)^J * J.factorial) * 2^bits ≤
      (2 : ℝ)^B)
    (hrow : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k
      (hx : chartKeep C Q label (src u i k)) j t,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (sectionValue C.U (C.coord t) (gridBlock Q label (src u i k) j).toMul.left
          (hx j))‖ ≤ (p : ℝ)^e)
    (ho : ∀ v ∉ receivingPlaces F place, ∀ u i, i ∉ bad v → ∀ k r,
      v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^f v) :
    let b := jointRate place p B f
    (∀ v, 0 ≤ b v) ∧
      (∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
        v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b v) ∧
      ∀ q, coefficientCost q b aa ≤ H + B := by
  refine letterGoodFiniteJoint raw bad p place f aa B H hf hB hcost ?_ ho
  intro w u i hi k r
  exact (goodRowValue C Q label p place ((receivingIndex F place).symm w) hn e
    (src u i k) _ (hden _) (hrow w u i hi k) hb (clear u i k r)).trans hscale

end Q484.PositiveSection
