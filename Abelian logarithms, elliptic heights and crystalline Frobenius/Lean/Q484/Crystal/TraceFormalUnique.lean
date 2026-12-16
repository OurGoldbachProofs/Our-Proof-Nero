import Mathlib

namespace Q484.Crystal

open IsLocalRing

theorem trace_formal_unique {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    [IsLocalRing A] (V : WeierstrassCurve L) (z w w' : A)
    (hz : z ∈ maximalIdeal A) (hw : w ∈ maximalIdeal A) (hw' : w' ∈ maximalIdeal A)
    (h : w = z^3 + algebraMap L A V.a₁*z*w + algebraMap L A V.a₂*z^2*w +
      algebraMap L A V.a₃*w^2 + algebraMap L A V.a₄*z*w^2 + algebraMap L A V.a₆*w^3)
    (h' : w' = z^3 + algebraMap L A V.a₁*z*w' + algebraMap L A V.a₂*z^2*w' +
      algebraMap L A V.a₃*w'^2 + algebraMap L A V.a₄*z*w'^2 + algebraMap L A V.a₆*w'^3) :
    w = w' := by
  let q := algebraMap L A V.a₁*z + algebraMap L A V.a₂*z^2 +
    algebraMap L A V.a₃*(w+w') + algebraMap L A V.a₄*z*(w+w') +
    algebraMap L A V.a₆*(w^2 + w*w' + w'^2)
  have hq : q ∈ maximalIdeal A := by
    let I := maximalIdeal A
    have hs := I.add_mem hw hw'
    have hc := I.add_mem (I.add_mem (I.mul_mem_left w hw) (I.mul_mem_left w hw'))
      (I.mul_mem_left w' hw')
    unfold q
    simp only [sq]
    exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.mul_mem_left _ hz)
      (I.mul_mem_left _ (I.mul_mem_left z hz))) (I.mul_mem_left _ hs))
      (I.mul_mem_left _ hs)) (I.mul_mem_left _ hc)
  have hu := isUnit_one_sub_self_of_mem_nonunits q ((mem_maximalIdeal q).mp hq)
  have he : (1-q)*(w-w') = 0 := by
    unfold q
    linear_combination h - h'
  apply sub_eq_zero.mp
  exact hu.mul_left_cancel (he.trans (mul_zero _).symm)

end Q484.Crystal
