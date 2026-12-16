import Q484.JointCrystal.CurveBoxJetPolynomial
import Q484.JointCrystal.CurveBoxJetPull

namespace Q484.JointCrystal
open MvPolynomial

theorem curveBoxJetVertical {K : Type*} [Field K] (x : DualNumber K) (t : K)
    (hx : x.fst = 1) : -(x*(curveBoxJetUnit t).val).snd = -x.snd+t := by
  change -(x.fst*(-t)+x.snd*1) = _
  rw [hx]
  ring

theorem curveBoxJetSum {K : Type*} [Field K] (x y z : DualNumber K)
    (hx : x.fst = 1) (hy : y.fst = 1) (hz : z.fst = 1)
    (f g : MvPolynomial Bool K) (hg : eval 0 g ≠ 0)
    (law : z * curveBoxJetPolynomial K g = x*y*curveBoxJetPolynomial K f)
    (m : K) (val : eval 0 f = eval 0 g)
    (deriv : (curveBoxJetPolynomial K f).snd - (curveBoxJetPolynomial K g).snd =
      eval 0 g*m) :
    -z.snd = -x.snd + -y.snd - m := by
  have e := congrArg TrivSqZeroExt.snd law
  change z.fst * (curveBoxJetPolynomial K g).snd + z.snd * (curveBoxJetPolynomial K g).fst =
    x.fst*y.fst * (curveBoxJetPolynomial K f).snd +
      (x.fst*y.snd+x.snd*y.fst) * (curveBoxJetPolynomial K f).fst at e
  rw [hx,hy,hz,curveBoxJetPolynomial_fst,curveBoxJetPolynomial_fst,val] at e
  apply mul_right_cancel₀ hg
  linear_combination -e - deriv

end Q484.JointCrystal
