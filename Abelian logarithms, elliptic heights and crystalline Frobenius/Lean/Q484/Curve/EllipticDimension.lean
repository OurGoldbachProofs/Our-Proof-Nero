import Q484.Curve.TraceCharts
import Q484.Rank.PowerBaseObject

namespace Q484.Curve
open Module Q484.Geometry Q484.Rank Q484.TangentBase CategoryTheory
open scoped CategoryTheory.MonObj

local notation "Ω" => AlgebraicClosure ℚ

/-- Compare the differential coordinates of a rational chart after base
change with the given coordinate on the geometric fibre. -/
theorem ellipticDimension (E : AbelianVariety ℚ)
    (D : (powerBaseObject E).parameters (Fin 1))
    (goodD : (powerBaseObject E).goodParameters D) :
    finrank ℚ (lieSpace E.variety E.origin) = 1 := by
  obtain ⟨g,C,goodC⟩ := E.exists_goodParameters
  have h : baseOrigin Ω E.origin = (powerBaseObject E).origin := traceBaseOriginOne E
  calc
    finrank ℚ (lieSpace E.variety E.origin) = Fintype.card (Fin g) :=
      (card_eq_lie_finrank E C goodC).symm
    _ = finrank Ω (lieSpace (ambientBase E.variety Ω) (baseOrigin Ω E.origin)) := by
      rw [(baseCoordinates Ω C goodC).finrank_eq, Module.finrank_pi]
    _ = finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) :=
      congrArg (fun x : fieldSource Ω ⟶ ambientBase E.variety Ω =>
        finrank Ω (lieSpace (ambientBase E.variety Ω) x)) h
    _ = 1 := by simpa using (card_eq_lie_finrank (powerBaseObject E) D goodD).symm

end Q484.Curve
