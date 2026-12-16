import Q484.Geometry.BasisLog
import Q484.Rank.BostDimension
import Q484.Geometry.TotalFinite

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Both logarithms in prescribed algebraic tangent bases. Each differential
is the corresponding coordinate functional, and every chart with those
differentials normalizes the same additive logarithm. -/
def basisLogarithmsAt (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (A : AbelianVariety K) (E : VectorExtension A) : Prop :=
  let g := finrank K (lieSpace A.variety A.origin)
  finrank K (lieSpace E.total E.origin) = 2 * g ∧
  Nonempty (Basis (Fin (2 * g)) K (lieSpace E.total E.origin)) ∧
  Nonempty (Basis (Fin g) K (lieSpace A.variety A.origin)) ∧
  Function.Surjective (E.project (fieldSource K)) ∧
  (∀ b : Basis (Fin (2 * g)) K (lieSpace E.total E.origin),
    (∃ C : E.parameters (Fin (2 * g)), E.goodParameters C ∧
      ∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) ∧
    ∃ log : E.points →+ (Fin (2 * g) → L),
      (∀ C : E.parameters (Fin (2 * g)), E.goodParameters C →
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
        E.normalizedLog p C log) ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        AlgebraicIndependent K (log x)) ∧
  ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
    (∃ C : A.parameters (Fin g), A.goodParameters C ∧
      ∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) ∧
    (∀ C : A.parameters (Fin g), A.goodParameters C →
      (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) →
      A.normalizedLog p C (A.basisLog b p L)) ∧
    ∀ x : A.points, A.cyclicDense x → AlgebraicIndependent K (A.basisLog b p L x)

theorem all_places_basis_logarithms
    (univ : allPlacesUniversalLogarithm) (abel : allPlacesAbelianLogarithm)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal)
    (dim : Q484.Rank.BostDimension A) : basisLogarithmsAt K p L A E := by
  let g := finrank K (lieSpace A.variety A.origin)
  have he : finrank K (lieSpace E.total E.origin) = 2 * g := by
    rw [Q484.Rank.extension_lie_dimension E, dim.degree E hu, two_mul]
  have := E.tangent_finite
  have hA := lieSpace_finite A.variety A.origin
  obtain ⟨onto, main⟩ := univ K p L hd A E hu
  refine ⟨he, ?_, ⟨Module.finBasis K (lieSpace A.variety A.origin)⟩, onto, ?_, ?_⟩
  · change Nonempty (Basis (Fin (2 * g)) K (lieSpace E.total E.origin))
    rw [← he]
    exact ⟨Module.finBasis K (lieSpace E.total E.origin)⟩
  · intro b
    obtain ⟨C,hc,ec⟩ := E.basisChart b
    obtain ⟨f,hf,hi⟩ := main _ C hc
    refine ⟨⟨C,hc,ec⟩, f, ?_, hi⟩
    intro D hD ed
    obtain ⟨u,hu',_⟩ := main _ D hD
    have eq := E.normalizedLog_same_differentials C D hc hD
      (fun v i => (ec v i).trans (ed v i).symm) p f u hf hu'
    exact eq.symm ▸ hu'
  · intro b
    refine ⟨A.trivialExtension.basisChart b, A.basisLog_normalized b p L, ?_⟩
    intro x hx
    exact A.basisLog_independent b p L hd abel x ((A.cyclicDense_iff_denseRange x).mp hx)

end Q484.Geometry
#print axioms Q484.Geometry.all_places_basis_logarithms
