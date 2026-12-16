import Q484.Curve.AmbientGlobalLog
import Q484.Geometry.BasisLog

namespace Q484.Curve
open Q484.Geometry Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology AbelianVariety.ambientTopology fieldPointTopology

variable {F L : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField L] [CharZero L] [Algebra F L] [CompleteSpace L]
    (A : AbelianVariety F) {d : ℕ} (b : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]

theorem ambient_basis_log
    (dense : DenseRange (A.extend L)) :
    ∃! H : A.pointsOver L →+ (Fin d → L),
      Continuous H ∧
      (∀ x, H (A.extend L x) =
        A.basisLog b p L x) ∧
      ∀ C : A.parameters (Fin d), A.goodParameters C →
        (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) →
        AmbientLogGerm A.trivialExtension C H := by
  have he (C : A.parameters (Fin d)) (hc : A.goodParameters C)
      (ec : ∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) :=
    ambient_global_log A.trivialExtension C p (A.trivial_goodParameters C hc)
      (A.basisLog b p L) (A.basisLog_normalized b p L C hc ec) dense
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  obtain ⟨H,hH,eH,_⟩ := he C hc ec
  have uniq (G : A.pointsOver L →+ (Fin d → L)) (hG : Continuous G)
      (eG : ∀ x, G (A.extend L x) =
        A.basisLog b p L x) : G = H := by
    apply AddMonoidHom.ext
    intro x
    refine closure_minimal (s := Set.range (A.extend L)) (t := {y | G y = H y}) ?_ (isClosed_eq hG hH) (dense x)
    rintro _ ⟨y,rfl⟩
    exact (eG y).trans (eH y).symm
  refine ⟨H,⟨hH,eH,?_⟩,fun G h => uniq G h.1 h.2.1⟩
  intro D hd ed
  obtain ⟨G,hG,eG,h⟩ := he D hd ed
  exact (uniq G hG eG) ▸ h

end Q484.Curve



