import Q484.Geometry.SmallChart
import Q484.Geometry.AnalyticSubgroups
import Q484.Geometry.AdditionDerivative
import Q484.Geometry.AnalyticLog

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (C : E.parameters ρ)

attribute [local instance] ambientTopology

def ambientCoord (x : E.ambientPoints L) : ρ → L :=
  if h : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U then C.eval x.toMul h else 0

theorem ambientCoord_continuousAt (x : E.ambientPoints L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    ContinuousAt (E.ambientCoord C) x := by
  apply continuousAt_pi.mpr
  intro i
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp hV
  have hset : IsOpen {y : E.ambientPoints L | ∃ h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      C.eval y.toMul h i ∈ W} :=
    fieldPoint_isOpen (A := E.total) (L := L) C.U (C.coord i) W ho
  have hxm : C.eval x.toMul hx i ∈ W := by
    change E.ambientCoord C x i ∈ W at hm
    simpa only [ambientCoord, dite_eq_left hx] using hm
  apply Filter.mem_of_superset (hset.mem_nhds (show x ∈ _ from ⟨hx,hxm⟩))
  intro y hy
  obtain ⟨h,hh⟩ := hy
  change E.ambientCoord C y i ∈ V
  rw [ambientCoord, dite_eq_left h]
  exact hw hh

end
end Q484.Geometry.VectorExtension

