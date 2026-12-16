import Q484.JointCrystal.CurveBoxJetEval

namespace Q484.JointCrystal
open MvPolynomial Filter

theorem curveBoxJetGerm {K R S α : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (M : Submonoid R) [IsLocalization M S]
    (π : MvPolynomial Bool K →ₐ[K] R) (sur : Function.Surjective π)
    (v : S →ₐ[K] DualNumber K)
    (ht : v (algebraMap R S (π (X false))) = DualNumber.eps)
    (hw : v (algebraMap R S (π (X true))) = 0) (u : S)
    {l : Filter α} {t w : α → K} (ev : S →+* Germ l K) (a : α → K)
    (he : ev u = ↑a)
    (hπ : ∀ f, ev (algebraMap R S (π f)) =
      ↑(fun i => eval (curveBoxOriginPair (t i) (w i)) f)) :
    ∃ f g : MvPolynomial Bool K, eval 0 g ≠ 0 ∧
      v u * curveBoxJetPolynomial K g = curveBoxJetPolynomial K f ∧
      u * algebraMap R S (π g) = algebraMap R S (π f) ∧
      ∀ᶠ i in l, a i * eval (curveBoxOriginPair (t i) (w i)) g =
        eval (curveBoxOriginPair (t i) (w i)) f := by
  obtain ⟨f,g,nz,jet,h⟩ := curveBoxJetEval M π sur v ht hw u
  refine ⟨f,g,nz,jet,h,?_⟩
  have eq := congrArg ev h
  rw [map_mul,he,hπ,hπ,← Germ.coe_mul] at eq
  exact Germ.coe_eq.mp eq

end Q484.JointCrystal
