import Q473Plus.Volume.KaehlerCoordinates

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

theorem top_differential_coefficient
    (B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)) (x : Fin d → S) :
    B.det (fun i => KaehlerDifferential.D ℂ S (x i)) =
      (Matrix.of fun i j => coordinateDerivation B j (x i)).det := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rfl

end Q473Plus.Volume.Cartier
