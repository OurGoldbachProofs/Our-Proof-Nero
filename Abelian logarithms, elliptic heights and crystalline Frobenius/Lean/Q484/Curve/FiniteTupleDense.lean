import Q484.Curve.MultiPrimitive
import Q484.Curve.MultiSimpleRoot
import Q484.Curve.MultiEval
import Q484.Curve.PrimitiveSpecialization
import Q484.Curve.PolynomialFractionGerm
import Q484.Curve.RootDescend
import Q484.Curve.TupleDescend

namespace Q484.Curve
open Filter Topology Polynomial

set_option maxHeartbeats 1900000 in
theorem finite_tuple_dense (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Algebra F L]
    (dense : DenseRange (algebraMap F L)) {ι : Type} [Fintype ι] (x : ι → L)
    (R : Finset (MvPolynomial ι F)) (hr : ∀ r ∈ R, MvPolynomial.aeval x r = 0) :
    x ∈ closure (Set.range (fun y : {y : ι → F // ∀ r ∈ R, MvPolynomial.aeval y r = 0} =>
      fun i => algebraMap F L (y.val i))) := by
  classical
  obtain ⟨τ,hτ,u,b,P,hu,hp,hd,⟨c,hc,hmin⟩,rep⟩ := multiPrimitive F (Finset.univ.image x)
  obtain ⟨g,hg,hgu,hroot⟩ := multiSimpleRoot (algebraMap F L) P u b hp hd
  let φ := multi_eval F g
  have cont := multi_eval_continuous F g u hg.continuousAt
  have eval (Q : (MvPolynomial τ F)[X]) :
      φ u Q = Q.eval₂ (MvPolynomial.aeval u).toRingHom b := by
    rw [show φ u Q = _ from multi_eval_apply F g u Q,hgu]
  have hP : ∀ᶠ z in 𝓝 u, φ z P = 0 := by
    filter_upwards [hroot] with z hz
    rw [show φ z P = _ from multi_eval_apply F g z P]
    exact hz
  have rel (Q : (MvPolynomial τ F)[X]) (hQ : φ u Q = 0) :
      ∀ᶠ z in 𝓝 u, φ z Q = 0 := by
    obtain ⟨D,hD,S,he⟩ := primitive_specialization u hu b P Q c hc hmin
      ((eval Q).symm.trans hQ)
    have hne : φ u (C D) ≠ 0 := by rw [eval,eval₂_C]; exact hD
    filter_upwards [hP,(cont (C D)).eventually_ne hne] with z hz hn
    have h := congrArg (φ z) he
    rw [map_mul,map_mul,hz,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  choose p q hq hx using fun i => rep (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hq' (i : ι) : φ u (q i) ≠ 0 := by rw [eval]; exact hq i
  let f := fun z i => φ z (p i) / φ z (q i)
  have hf : ContinuousAt f u := continuousAt_pi.mpr fun i =>
    (cont (p i)).div (cont (q i)) (hq' i)
  have eq : f u = x := by
    funext i
    unfold f
    rw [eval,eval]
    exact (hx i).symm
  rw [← eq]
  apply tuple_descend F dense u f hf R
  · intro r h
    apply polynomial_fraction_relation φ u cont p q hq' rel r
    change MvPolynomial.aeval (f u) r = 0
    rw [eq]
    exact hr r h
  · have hn : φ u P.derivative ≠ 0 := by rw [eval]; exact hd
    filter_upwards [hP,(cont P.derivative).eventually_ne hn] with z hz hdz
    intro ha i
    choose w hw using ha
    have ew : algebraMap F L ∘ w = z := funext hw
    subst z
    unfold φ at hz
    rw [multi_eval_apply] at hz hdz
    have hh := (rootDescend w P _ hz hdz).2
    obtain ⟨a,ha⟩ := hh (p i)
    obtain ⟨d,hd⟩ := hh (q i)
    refine ⟨a / d,?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) ha hd

end Q484.Curve


