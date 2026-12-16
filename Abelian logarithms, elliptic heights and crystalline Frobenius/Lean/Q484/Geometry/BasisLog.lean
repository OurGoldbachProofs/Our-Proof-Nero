import Q484.Geometry.LogSame
import Q484.Geometry.BasisChart

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety
noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (A : AbelianVariety K) {n : ℕ} (b : Basis (Fin n) K (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [Algebra K L]

theorem exists_unique_basisLog :
    ∃! log : A.points →+ (Fin n → L),
      ∀ C : A.parameters (Fin n), A.goodParameters C →
        (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) →
        A.normalizedLog p C log := by
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  obtain ⟨f,hf,huniq⟩ := A.exists_unique_normalizedLog (L := L) p C hc
  refine ⟨f, ?_, fun g hg => huniq g (hg C hc ec)⟩
  intro D hd ed
  obtain ⟨g,hg,_⟩ := A.exists_unique_normalizedLog (L := L) p D hd
  have he := A.trivialExtension.normalizedLog_same_differentials C D hc hd
    (fun v i => (ec v i).trans (ed v i).symm) p f g hf hg
  exact he.symm ▸ hg

def basisLog : A.points →+ (Fin n → L) :=
  (A.exists_unique_basisLog b p L).exists.choose

theorem basisLog_normalized (C : A.parameters (Fin n)) (hc : A.goodParameters C)
    (ec : ∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) :
    A.normalizedLog p C (A.basisLog b p L) :=
  (A.exists_unique_basisLog b p L).exists.choose_spec C hc ec

theorem basisLog_independent [IsAlgClosed K] [IsAlgClosed L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (main : allPlacesAbelianLogarithm) (x : A.points)
    (hx : DenseRange (fun m : ℤ => pointSupport A.variety (m • x).toMul)) :
    AlgebraicIndependent K (A.basisLog b p L x) := by
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  obtain ⟨log,hn,hi⟩ := main K p L hd A n C hc
  rw [A.normalizedLog_unique p C _ log (A.basisLog_normalized b p L C hc ec) hn]
  exact hi x ((A.cyclicDense_iff_denseRange x).mpr hx)

end
end Q484.Geometry.AbelianVariety

