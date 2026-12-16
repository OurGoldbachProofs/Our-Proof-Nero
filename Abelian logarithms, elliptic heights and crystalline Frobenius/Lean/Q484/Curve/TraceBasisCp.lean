import Q484.Curve.TraceBasisStrict
import Q484.Rank.ComplexPadic

namespace Q484.Curve
open Module Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option maxHeartbeats 1800000

local notation "Ω" => AlgebraicClosure ℚ

variable (A : AbelianVariety ℚ)
  (D : (powerBaseObject A).parameters (Fin 4)) (hd : (powerBaseObject A).goodParameters D)
  (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
  (p : ℕ) [Fact p.Prime] (emb : Ω →+* PadicComplex p)

/-- The logarithm in basis b, with scalar extension determined by the specified embedding. -/
def traceBasisCp : A.pointsOver Ω →+ (Fin 4 → PadicComplex p) :=
  letI : Algebra Ω (PadicComplex p) := emb.toAlgebra
  ((powerBaseObject A).basisLog b p (PadicComplex p)).comp (extendedPoints A).toAddMonoidHom

include hd in
theorem traceStrict_basisCp
    (hs : letI : Algebra Ω (PadicComplex p) := emb.toAlgebra
          ∃ g : (powerBaseObject A).points →+ (Fin 4 → PadicComplex p),
            (powerBaseObject A).normalizedLog p D g ∧
            divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
              (g.comp (extendedPoints A).toAddMonoidHom) (PadicComplex p)) :
    divisionSet (A.extend Ω).range ⊂
      logPreimage (A.extend Ω).range (traceBasisCp A b p emb) (PadicComplex p) := by
  letI : Algebra Ω (PadicComplex p) := emb.toAlgebra
  obtain ⟨g,hg,hstrict⟩ := hs
  exact traceStrict_basis A D hd b p g hg hstrict

include hd in
theorem traceStrict_allBasisCp
    (strict : ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k],
      ∃ g : (powerBaseObject A).points →+ (Fin 4 → k),
        (powerBaseObject A).normalizedLog q D g ∧
        divisionSet (A.extend Ω).range ⊂
          logPreimage (A.extend Ω).range (g.comp (extendedPoints A).toAddMonoidHom) k) :
    ∀ (basis : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
      (q : ℕ) [Fact q.Prime] (embedding : Ω →+* PadicComplex q),
      divisionSet (A.extend Ω).range ⊂
        logPreimage (A.extend Ω).range (traceBasisCp A basis q embedding) (PadicComplex q) := by
  intro basis q _ embedding
  letI : Algebra Ω (PadicComplex q) := embedding.toAlgebra
  exact traceStrict_basisCp A D hd basis q embedding (strict q (k := PadicComplex q))

end
end Q484.Curve
