import Q473Plus.Volume.KaehlerTop

namespace Q473Plus.Volume.Cartier

variable {d : ℕ} {R L : Type} [CommRing R] [CommRing L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L]
    [Algebra.FormallyEtale R L]

noncomputable def localBasisAtGenericPoint (L : Type) [CommRing L]
    [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [Algebra.FormallyEtale R L]
    (B : Module.Basis (Fin d) R (KaehlerDifferential ℂ R)) :
    Module.Basis (Fin d) L (KaehlerDifferential ℂ L) :=
  (B.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R L)

theorem local_top_at_generic_point
    (B : Module.Basis (Fin d) R (KaehlerDifferential ℂ R)) (x : Fin d → R) :
    algebraMap R L (B.det (fun i => KaehlerDifferential.D ℂ R (x i))) =
      (localBasisAtGenericPoint L B).det
        (fun i => KaehlerDifferential.D ℂ L (algebraMap R L (x i))) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R L
  change algebraMap R L (B.repr (KaehlerDifferential.D ℂ R (x j)) i) =
    (B.baseChange L).repr (e.symm (KaehlerDifferential.D ℂ L (algebraMap R L (x j)))) i
  unfold e
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end Q473Plus.Volume.Cartier
