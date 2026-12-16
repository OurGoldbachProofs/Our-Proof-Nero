import Q484.Geometry.AbelianTopology

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Q484.Rank
open Q484.Geometry

/-- Properness survives extension of the ground field. The second projection
is therefore quasi-compact and locally of finite type over a field. -/
theorem baseNoetherianScheme (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] :
    AlgebraicGeometry.IsNoetherian
      (Limits.pullback A.variety.hom (fieldSpecMap ℚ K) : Scheme) := by
  have hp : IsProper (Limits.pullback.snd A.variety.hom (fieldSpecMap ℚ K)) := by
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian
    (Limits.pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  have hcompact := QuasiCompact.compactSpace_of_compactSpace
    (Limits.pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  exact ⟨⟩

theorem baseNoetherian (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] :
    NoetherianSpace ↥(Limits.pullback A.variety.hom (fieldSpecMap ℚ K) : Scheme) := by
  have := baseNoetherianScheme A K
  infer_instance

end Q484.Rank
