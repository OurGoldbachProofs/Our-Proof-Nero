import Q484.PositiveSection.LetterGoodFiniteIdeal
import Q484.PositiveSection.LetterGoodFiniteOther
import Q484.PositiveSection.LetterGoodFiniteRow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open IsDedekindDomain
set_option Elab.async false
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField

set_option maxHeartbeats 1800000 in
theorem letterFiniteRowsRate {K F I D S : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    (raw : S → Matrix (I × D) (I × D) F) (bad : FinitePlace F → Finset I)
    (src : I → FullGrid (Fin n) N)
    (den : FullGrid (Fin n) N → Ideal (𝓞 F))
    (hden : ∀ x, maximalRow C Q label x (den x))
    {bits d a b₀ J e : ℕ} (hb : 0 < b₀)
    (clear : ∀ u i k r, IdealClears (letterIdeal (den (src i)) bits d a b₀ J)
      (raw u (i,k) (i,r)))
    (g : FinitePlace F → ℝ) (G : ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ q, coefficientCost q g (fun _ => 0) ≤ G)
    (aa : InfinitePlace F → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hscale : ((p : ℝ)^e)^d * ((((p : ℝ)^e)^a * b₀)^J * J.factorial) * 2^bits ≤
      (2 : ℝ)^B)
    (hrow : ∀ (w : ↥(receivingPlaces F place)) i, i ∉ bad w.val →
      ∀ (hx : chartKeep C Q label (src i)) j t,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (sectionValue C.U (C.coord t) (gridBlock Q label (src i) j).toMul.left
          (hx j))‖ ≤ (p : ℝ)^e)
    (ht : ∀ v ∉ receivingPlaces F place, ∀ i, i ∉ bad v → chartKeep C Q label (src i) →
      v (((src i).1.val : F) / N) ≤ Real.exp (g v))
    (hz : ∀ v ∉ receivingPlaces F place, ∀ i, i ∉ bad v →
      ∀ (h : chartKeep C Q label (src i)) j t,
        v (sectionValue C.U (C.coord t) (gridBlock Q label (src i) j).toMul.left (h j)) ≤
          Real.exp (g v)) :
    ∃ b : FinitePlace F → ℝ,
      (∀ v : ↥(primesOverFinset place (𝓞 F)),
        b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
          receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ v, 0 ≤ b v) ∧
      (∀ q, coefficientCost q b aa ≤
        (Real.log (((2 ^ bits * b₀ ^ J * J.factorial : ℕ) : ℝ)) +
          ((d + a * J : ℕ) : ℝ) * G) / Real.log 2 + coefficientCost ∅ (fun _ => 0) aa + B) ∧
      ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
        v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b v := by
  obtain ⟨f,hf,hcost,hother⟩ := letterGoodFiniteOther g hg G hc aa bits d a b₀ J hb
  have ho : ∀ v ∉ receivingPlaces F place, ∀ u i, i ∉ bad v → ∀ k r,
      v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^f v := by
    intro v hv u i hi k r
    exact hother v _ _ (letterGoodFiniteRow C Q label v (src i) _ (hden _)
      (Real.one_le_exp (hg v)) (ht v hv i hi) (hz v hv i hi)) (clear u i k r)
  obtain ⟨hnn,hr,hs⟩ := letterGoodFiniteIdeal C Q label p place hn raw bad
    (fun _ i _ => src i) den hden hb clear f aa B _ hf hB hcost hscale
    (fun w _ i hi _ => hrow w i hi) ho
  exact ⟨jointRate place p B f, jointRate_receive place p B f, hnn, hs, hr⟩

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterFiniteRowsRate
