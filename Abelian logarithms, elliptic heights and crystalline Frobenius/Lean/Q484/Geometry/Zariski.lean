import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Q484.Geometry

noncomputable section
universe u

variable {K : Type u} [Field K]

abbrev fieldSource (K : Type u) [Field K] := Over.mk (𝟙 (Spec (.of K)))

variable (A B : Over (Spec (.of K)))

/-- Evaluate at the unique underlying point of the spectrum of the field. -/
def pointSupport (x : fieldSource K ⟶ A) : A.left :=
  x.left (⊥ : PrimeSpectrum K)

abbrev pointZariski : TopologicalSpace (fieldSource K ⟶ A) :=
  TopologicalSpace.induced (pointSupport A) inferInstance

attribute [local instance] pointZariski

theorem pointZariski_noetherian [TopologicalSpace.NoetherianSpace (↥A.left)] :
    TopologicalSpace.NoetherianSpace (fieldSource K ⟶ A) :=
  Topology.IsInducing.noetherianSpace (i := pointSupport A) ⟨rfl⟩

theorem pointZariski_continuous (f : A ⟶ B) :
    Continuous (fun x : fieldSource K ⟶ A => x ≫ f) := by
  have hA : Topology.IsInducing (pointSupport A) := ⟨rfl⟩
  have hB : Topology.IsInducing (pointSupport B) := ⟨rfl⟩
  exact hB.continuous_iff.mpr (f.left.continuous.comp hA.continuous)

end

end Q484.Geometry
