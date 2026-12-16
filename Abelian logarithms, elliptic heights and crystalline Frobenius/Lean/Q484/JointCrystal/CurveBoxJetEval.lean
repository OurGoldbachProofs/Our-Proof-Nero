import Q484.JointCrystal.CurveBoxJetPolynomial

namespace Q484.JointCrystal
open MvPolynomial

theorem curveBoxJetEval {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (M : Submonoid R) [IsLocalization M S]
    (π : MvPolynomial Bool K →ₐ[K] R) (sur : Function.Surjective π)
    (v : S →ₐ[K] DualNumber K)
    (ht : v (algebraMap R S (π (X false))) = DualNumber.eps)
    (hw : v (algebraMap R S (π (X true))) = 0) (u : S) :
    ∃ f g : MvPolynomial Bool K, eval 0 g ≠ 0 ∧
      v u * curveBoxJetPolynomial K g = curveBoxJetPolynomial K f ∧
      u * algebraMap R S (π g) = algebraMap R S (π f) := by
  have e : (v.comp (IsScalarTower.toAlgHom K R S)).comp π = curveBoxJetPolynomial K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [curveBoxJetPolynomial,aeval_X]
    cases i
    · exact ht
    · exact hw
  have he (p : MvPolynomial Bool K) :
      v (algebraMap R S (π p)) = curveBoxJetPolynomial K p :=
    DFunLike.congr_fun e p
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M u
  change u * algebraMap R S b.val = algebraMap R S a at h
  obtain ⟨f,hf⟩ := sur a
  obtain ⟨g,hg⟩ := sur b.val
  rw [← hg,← hf] at h
  refine ⟨f,g,?_,?_,h⟩
  · rw [← curveBoxJetPolynomial_fst g,← he,hg]
    exact ((IsLocalization.map_units S b).map v |>.map (TrivSqZeroExt.fstHom K K K)).ne_zero
  · rw [← he,← he,← map_mul,h]

end Q484.JointCrystal
