import Q484.Curve.TraceChartChange
import Q484.Curve.SchemeStrict
import Q484.Curve.ExtendedEnd
import Q484.Rank.PowerBaseObject
import Q484.Geometry.BasisLog

namespace Q484.Curve
open Module Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ

set_option maxHeartbeats 1800000 in
theorem traceStrict_basis (A : AbelianVariety ℚ)
    (D : (powerBaseObject A).parameters (Fin 4)) (hd : (powerBaseObject A).goodParameters D)
    (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[p] k] [Algebra Ω k]
    (g : (powerBaseObject A).points →+ (Fin 4 → k))
    (hg : (powerBaseObject A).normalizedLog p D g)
    (hs : divisionSet (A.extend Ω).range ⊂
      logPreimage (A.extend Ω).range (g.comp (extendedPoints A).toAddMonoidHom) k) :
    divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
      (((powerBaseObject A).basisLog b p k).comp (extendedPoints A).toAddMonoidHom) k := by
  obtain ⟨C,hc,ec⟩ := (powerBaseObject A).trivialExtension.basisChart b
  let f := (powerBaseObject A).basisLog b p k
  have hf := (powerBaseObject A).basisLog_normalized b p k C hc ec
  obtain ⟨T,hT⟩ := traceChartChange (powerBaseObject A) C D hc hd p f g hf hg
  let Γ := (A.extend Ω).range
  have he : Γ.map (AddEquiv.refl _).toAddMonoidHom = Γ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hx => ⟨x,hx,rfl⟩
  exact scheme_strict (AddEquiv.refl _) Γ Γ he (f.comp (extendedPoints A).toAddMonoidHom)
    (g.comp (extendedPoints A).toAddMonoidHom) T (fun x => hT (extendedPoints A x)) hs

end
end Q484.Curve

