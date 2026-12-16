import Q484.JointCrystal.CurveBoxGermDefect
import Q484.JointCrystal.CurveBoxGermExtension
import Q484.JointCrystal.CurveBoxGermTranslate
import Q484.JointCrystal.CurveBoxGermSlope
import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal
open Filter Q484.Crystal
set_option maxHeartbeats 1800000

theorem curveBoxGermVector {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [Infinite W.Point]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ W.Point) (κ : K →+ G) (b : G → K),
      Function.Injective κ ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ ∃ t, κ t = x) ∧
      (∀ x t, b (x+κ t) = b x+t) ∧
      (∀ x y, π x ≠ 0 → π y ≠ 0 → affineCoords W (π x) false ≠ affineCoords W (π y) false →
        b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) ∧
      Function.Bijective (fun x => (π x,b x)) := by
  classical
  let F : W.Point → Germ (cofinite : Filter W.Point) K :=
    fun P => if P = 0 then 0 else ↑(curveBoxSlope W P)
  have eq (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (ne : P ≠ Q) (op : P ≠ -Q) :
      F P + curveBoxGermTranslate P (F Q) =
        curveBoxGermConst (curveBoxSlope W P Q) + F (P+Q) := by
    have nz : P + Q ≠ 0 := fun e => op (eq_neg_of_add_eq_zero_left e)
    simp only [F,if_neg hp,if_neg hq,if_neg nz,curveBoxGermTranslate_coe,curveBoxGermConst_coe]
    exact Germ.coe_eq.mpr (show (fun R => curveBoxSlope W P R + curveBoxSlope W Q (P+R))
      =ᶠ[cofinite] (fun R => curveBoxSlope W P Q + curveBoxSlope W (P+Q) R) from
      curveBoxGermSlope W h₁ h₂ h₃ P Q hp hq ne op)
  obtain ⟨d,norm,sym,coc,gen⟩ := curveBoxGermDefect curveBoxGermConst
    curveBoxGermConst_injective curveBoxGermTranslate curveBoxGermTranslate_add
    curveBoxGermTranslate_zero curveBoxGermTranslate_const F (by simp [F])
    (curveBoxSlope W) (curveBoxSlope_comm W) eq
  obtain ⟨G,inst,π,κ,b,ki,sur,ker,vert,law,bij⟩ := curveBoxGermExtension d norm sym coc
  refine ⟨G,inst,π,κ,b,ki,sur,ker,vert,?_,bij⟩
  intro x y hx hy ne
  have aux := (trace_slope_coordinate_iff W (π y) (π x) hy hx).mpr
  rw [law,gen _ _ hx hy (fun e => ne (aux (.inl e)).symm) (fun e => ne (aux (.inr e)).symm)]

end Q484.JointCrystal
