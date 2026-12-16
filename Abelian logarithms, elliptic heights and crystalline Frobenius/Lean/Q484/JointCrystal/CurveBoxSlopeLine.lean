import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal
variable {K : Type*} [Field K] [CharZero K]

theorem curveBoxSlope_comm (W : WeierstrassCurve.Affine K) (P Q : W.Point) :
    curveBoxSlope W P Q = curveBoxSlope W Q P := by
  unfold curveBoxSlope
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem curveBoxSlopeLine [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (N : ℕ) (T U Q : W.Point) (hT : N • T = 0) (hU : N • U = 0) (hQ : N • Q ≠ 0)
    (ht : T ≠ 0) (hu : U ≠ 0) (ne : T ≠ U) (neg : T ≠ -U) :
    let l := 2 * curveBoxSlope W U Q * (affineCoords W T false - affineCoords W U false) +
      2 * affineCoords W U true + 2 * affineCoords W T true
    l = 2 * (affineCoords W T false - affineCoords W (U+Q) false) *
        (curveBoxSlope W U Q + curveBoxSlope W (U+Q) T) ∧
    l = 2 * (affineCoords W T false - affineCoords W (U+Q) false) *
        (curveBoxSlope W T U + curveBoxSlope W (T+U) Q) := by
  have hq : Q ≠ 0 := fun e => hQ (by rw [e,smul_zero])
  have hout : N • (U+Q) ≠ 0 := by rwa [smul_add,hU,zero_add]
  have hn : U+Q ≠ 0 := fun e => hout (by rw [e,smul_zero])
  have chord := curveBoxShortChord W h₁ h₂ h₃
  obtain ⟨_,_,_,hY⟩ := chord U Q hu hq (fun e => hQ (e ▸ hU))
    (by intro e; rw [e,smul_neg,neg_eq_zero] at hU; exact hQ hU)
  obtain ⟨_,hm,_⟩ := chord (U+Q) T hn ht (fun e => hout (e.symm ▸ hT))
    (by intro e; apply hout; rw [e,smul_neg,hT,neg_zero])
  have coc := curveBoxSlopeCocycle W h₁ h₂ h₃ N U T Q hU hT hQ hu ht ne.symm
    (fun e => neg (by rw [e,neg_neg]))
  rw [curveBoxSlope_comm W T (U+Q),curveBoxSlope_comm W U T,add_comm U T] at coc
  dsimp only
  rw [← coc,and_self]
  unfold curveBoxSlope
  linear_combination hY + hm

end Q484.JointCrystal
