import Q484.PositiveSection.ZeroJetRing
import Q484.PositiveSection.ZeroWordRing

namespace Q484.PositiveSection
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical
variable {F R σ : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] {d : ℕ}
    (D : Fin d → Derivation F R R) (ev : R →ₐ[F] F)

theorem zeroWordJet (x : σ → R) (q : MvPolynomial σ F) :
    algebraicJet (fun i => D i) ev (aeval x q) =
      letterCoeff q (fun i => algebraicJet (fun j => D j) ev (x i)) :=
  zeroWordJetOfRing D ev (zeroJetMul D ev) (zeroJetAdd D ev) (zeroJetConst D ev) x q

end Q484.PositiveSection
