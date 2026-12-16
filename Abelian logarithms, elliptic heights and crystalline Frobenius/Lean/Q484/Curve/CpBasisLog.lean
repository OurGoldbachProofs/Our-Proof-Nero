import Q484.Curve.AmbientBasisLog
import Q484.Curve.AffineDense
import Q484.Curve.ComplexPadicDense

namespace Q484.Curve
open Q484.Geometry Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology AbelianVariety.ambientTopology fieldPointTopology

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    (A : AbelianVariety F) {d : ℕ} (b : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] [Algebra F (PadicComplex p)]

theorem cp_ambient_torsion (E : VectorExtension A)
    (U : AddSubgroup (E.ambientPoints (PadicComplex p))) (ho : IsOpen (U : Set (E.ambientPoints (PadicComplex p))))
    (x : E.ambientPoints (PadicComplex p) ⧸ U) : ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
  ambient_quotient_torsion E p (ambient_dense_of_field E (complexPadicDense F p)) U ho x

noncomputable def cpBasisLog :
    A.pointsOver (PadicComplex p) →+ (Fin d → PadicComplex p) :=
  (ambient_basis_log A b p (ambient_dense_of_field A.trivialExtension
    (complexPadicDense F p))).exists.choose

theorem cpBasisLog_spec :
    Continuous (cpBasisLog A b p) ∧
    (∀ x, cpBasisLog A b p (A.extend (PadicComplex p) x) = A.basisLog b p (PadicComplex p) x) ∧
    ∀ C : A.parameters (Fin d), A.goodParameters C →
      (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) →
      AmbientLogGerm A.trivialExtension C (cpBasisLog A b p) :=
  (ambient_basis_log A b p (ambient_dense_of_field A.trivialExtension
    (complexPadicDense F p))).exists.choose_spec

end Q484.Curve



