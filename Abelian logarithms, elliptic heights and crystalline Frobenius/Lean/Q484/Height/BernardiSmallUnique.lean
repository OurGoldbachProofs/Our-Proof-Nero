import Mathlib

namespace Q484.Height
open Filter Topology

variable {K : Type*} [NormedField K] (a₂ a₄ a₆ : K)

theorem bernardi_small_unique {I : Type*} {l : Filter I} {t w v : I → K}
    (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    ∀ᶠ i in l,
      w i = t i^3 + a₂*t i^2*w i + a₄*t i*w i^2 + a₆*w i^3 →
      v i = t i^3 + a₂*t i^2*v i + a₄*t i*v i^2 + a₆*v i^3 →
      w i = v i := by
  let D : I → K := fun i =>
    1 - a₂*t i^2 - a₄*t i*(w i+v i) - a₆*(w i^2+w i*v i+v i^2)
  have hd : Tendsto D l (𝓝 1) := by
    have c (a : K) : Tendsto (fun _ : I => a) l (𝓝 a) := tendsto_const_nhds
    simpa [D] using (((c 1).sub ((c a₂).mul (ht.pow 2))).sub
      (((c a₄).mul ht).mul (hw.add hv))).sub
      ((c a₆).mul (((hw.pow 2).add (hw.mul hv)).add (hv.pow 2)))
  have hn : ∀ᶠ i in l, D i ≠ 0 :=
    hd.eventually (continuousAt_id.eventually_ne (show id (1 : K) ≠ 0 from one_ne_zero))
  filter_upwards [hn] with i hi ew ev
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (w i-v i)*D i = 0 by
    unfold D
    linear_combination ew - ev)).resolve_right hi

theorem bernardi_small_unique_nhds :
    ∀ᶠ z in 𝓝 ((0,0,0) : K × K × K),
      z.2.1 = z.1^3 + a₂*z.1^2*z.2.1 + a₄*z.1*z.2.1^2 + a₆*z.2.1^3 →
      z.2.2 = z.1^3 + a₂*z.1^2*z.2.2 + a₄*z.1*z.2.2^2 + a₆*z.2.2^3 →
      z.2.1 = z.2.2 := by
  have h : Continuous (id : K × K × K → K × K × K) := continuous_id
  exact bernardi_small_unique a₂ a₄ a₆ (I := K × K × K)
    (l := 𝓝 ((0,0,0) : K × K × K)) (t := Prod.fst)
    (w := fun z => z.2.1) (v := fun z => z.2.2)
    (h.fst.tendsto (0,0,0)) (h.snd.fst.tendsto (0,0,0)) (h.snd.snd.tendsto (0,0,0))

end Q484.Height
