import Q484.Smooth.SimplexMass

namespace Q484.Signed
open Q484.Smooth

variable {M : Type*}

theorem cm_mark_shear_coeff (p : MvPolynomial M ℂ) (d : M →₀ ℕ) :
    ‖p.coeff d‖ ≤ simplexMass p := by
  classical
  simpa only [Finset.sum_singleton] using simplexMass_partial p {d}

end Q484.Signed
