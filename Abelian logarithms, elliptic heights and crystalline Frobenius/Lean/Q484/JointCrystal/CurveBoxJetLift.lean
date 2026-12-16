import Q484.JointCrystal.CurveBoxJetPolynomial

namespace Q484.JointCrystal
open MvPolynomial Filter Topology

variable {K ι R : Type*} [NormedField K] [CommRing R] [Algebra K R]
    {l : Filter ι} [l.NeBot] {t w : ι → K}
    (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ i in l, t i ≠ 0)
    (hw : Tendsto (fun i => w i / t i) l (𝓝 0))
    (π : MvPolynomial Bool K →ₐ[K] R) (hs : Function.Surjective π)
    (r : R →+* Germ l K)
    (hπ : ∀ f, r (π f) = ↑(fun i => eval (curveBoxOriginPair (t i) (w i)) f))

include ht hn hw hπ in
theorem curveBoxJetKernel (f : MvPolynomial Bool K) (hf : π f = 0) :
    curveBoxJetPolynomial K f = 0 := by
  have hz : (fun i => eval (curveBoxOriginPair (t i) (w i)) f) =ᶠ[l] fun _ => 0 := by
    apply Germ.coe_eq.mp
    exact (hπ f).symm.trans ((congrArg r hf).trans (map_zero r))
  have hw' : Tendsto w l (𝓝 0) := by
    have h := hw.mul ht
    rw [zero_mul] at h
    exact h.congr' (hn.mono fun i hi => div_mul_cancel₀ _ hi)
  have h0 : eval 0 f = 0 := tendsto_nhds_unique
    ((curveBoxPolynomialLimit ht hw' f).congr' hz) tendsto_const_nhds
  apply TrivSqZeroExt.ext
  · exact (curveBoxJetPolynomial_fst f).trans h0
  · change (curveBoxJetPolynomial K f).snd = 0
    refine tendsto_nhds_unique (curveBoxJetPolynomialLimit ht hn hw f)
      ((tendsto_const_nhds (x := (0 : K))).congr' ?_)
    filter_upwards [hz] with i hi
    change eval (curveBoxOriginPair (t i) (w i)) f = 0 at hi
    simp only [hi,h0,sub_self,zero_div]

include ht hn hw hs hπ in
theorem curveBoxJetLift :
    ∃ v : R →ₐ[K] DualNumber K, ∀ f, v (π f) = curveBoxJetPolynomial K f := by
  have hk : RingHom.ker π.toRingHom ≤ RingHom.ker (curveBoxJetPolynomial K).toRingHom :=
    fun f hf => curveBoxJetKernel ht hn hw π r hπ f hf
  exact ⟨π.liftOfSurjective hs (curveBoxJetPolynomial K) hk,
    AlgHom.liftOfSurjective_apply π hs (curveBoxJetPolynomial K) hk⟩

end Q484.JointCrystal

