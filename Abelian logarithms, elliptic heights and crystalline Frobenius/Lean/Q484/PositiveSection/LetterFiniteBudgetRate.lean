import Q484.PositiveSection.LetterGoodFiniteRowsRate
import Q484.PositiveSection.LetterGoodFiniteScale
import Q484.PositiveSection.LetterOtherCost
import Q484.PositiveSection.LetterGoodFiniteOther
import Q484.PositiveSection.LetterGoodFiniteRow

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField

set_option maxHeartbeats 1800000 in
theorem letterFiniteBudgetRate {K F I D S : Type} [Field K] [NumberField K]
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
    (aa : InfinitePlace F → ℝ) (m₀ k : ℕ) (B δ r M₁ Hf Ha X : ℝ)
    (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁)
    (hG : G ≤ Hf) (he : (e:ℝ)*Real.log p ≤ Hf) (hX : 0 ≤ X) (ha : X ≤ Ha)
    (haa : coefficientCost ∅ (fun _ => 0) aa =
      (letterArchCost d J bits n k m₀ B δ r M₁ + ((d:ℝ)+J*m₀)*X)/Real.log 2)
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
          receivingCost p ((((d : ℝ) + a * (J : ℝ)) * e * Real.log p +
            J * Real.log b₀ + J * Real.log J) / Real.log 2 + bits)
            (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ v, 0 ≤ b v) ∧
      (∀ q, coefficientCost q b aa ≤
        2 * letterCost bits d a b₀ J n k m₀ B δ r M₁ Hf Ha / Real.log 2) ∧
      ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
        v (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b v := by
  have hp := (Fact.out : p.Prime).pos
  have hlog (l : ℕ) : 0 ≤ Real.log (l:ℝ) := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · simp [hl]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ l from hl))
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogp := hlog p
  have hlogb := hlog b₀
  have hlogJ := hlog J
  have hpos : 0 ≤ (((d : ℝ) + a * (J : ℝ)) * e * Real.log p +
        J * Real.log b₀ + J * Real.log J) / Real.log 2 + bits := by positivity
  obtain ⟨f,hrecv,hf,hcost,hfin⟩ := letterFiniteRowsRate C Q label p place hn raw bad src den hden
    hb clear g G hg hc aa _ hpos (letterGoodFiniteScale p e d a b₀ J bits hp hb) hrow ht hz
  refine ⟨f,hrecv,hf,fun q => (hcost q).trans ?_,hfin⟩
  rw [haa]
  have hother := letterOtherCost bits d a b₀ J n k m₀ B δ r M₁ Hf Ha G hb hG (hX.trans ha) hB hr hr' hM
  have hlocal := letterLocalCost bits d a b₀ J n k m₀ B δ r M₁ Hf Ha _ X he ha
  rw [← mul_assoc ((d:ℝ)+a*J) (e:ℝ) (Real.log p)] at hlocal
  rw [mul_div_assoc (2:ℝ)]
  linarith only [hother,hlocal]

end Q484.PositiveSection

