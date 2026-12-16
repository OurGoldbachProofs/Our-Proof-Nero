import Q473Plus.Volume.KaehlerTop

namespace Q473Plus.Volume.Cartier

variable (d : ℕ) (S : Type) [CommRing S] [Algebra ℂ S]
    [Algebra (MvPolynomial (Fin d) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

noncomputable def etaleParameterBasis :
    Module.Basis (Fin d) S (KaehlerDifferential ℂ S) :=
  ((KaehlerDifferential.mvPolynomialBasis ℂ (Fin d)).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ (MvPolynomial (Fin d) ℂ) S)

theorem etaleParameterBasis_eq (i : Fin d) :
    KaehlerDifferential.D ℂ S
      (algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i)) =
        etaleParameterBasis d S i := by
  unfold etaleParameterBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, ← LinearEquiv.symm_apply_eq]
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
    ℂ (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i)

end Q473Plus.Volume.Cartier
