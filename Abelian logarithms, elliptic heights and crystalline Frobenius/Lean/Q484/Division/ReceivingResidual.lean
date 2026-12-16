import Q484.Division.ReceivingGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Fin.CommRing
namespace Q484.Division
open Q484.Geometry Q484.Readout
noncomputable section

variable {I : Type} {N k : ℕ} [NeZero N]
    {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (Q : E.ambientPoints D) (label : (I → ZMod N) →+ E.ambientPoints D) (σ : D →ₐ[K] L)
    (z : E.ambientPoints L)

def receivingResidual (x : FullGrid I N) (j : Option I) : E.ambientPoints L :=
  receivingPoints E σ (gridBlock Q label x j) - (match j with
    | none => x.1.val • z
    | some _ => 0)

omit [NeZero N] in
theorem receivingResidual_torsion
    (hz : N • receivingPoints E σ Q = N • z) (x : FullGrid I N) (j : Option I) :
    N • receivingResidual E Q label σ z x j = 0 := by
  cases j with
  | none =>
    change N • (receivingPoints E σ (x.1.val • Q + label x.2.1) - x.1.val • z) = 0
    rw [map_add, map_nsmul, smul_sub, smul_add, smul_comm N x.1.val (receivingPoints E σ Q),
      hz, smul_comm N x.1.val z, ← map_nsmul, kummer_label_torsion, map_zero, add_zero, sub_self]
  | some i =>
    change N • (receivingPoints E σ (label (x.2.2 i)) - 0) = 0
    rw [sub_zero, ← map_nsmul, kummer_label_torsion, map_zero]

theorem residual_translate (x : FullGrid I N) (a : Option I → I → ZMod N)
    (j : Option I) :
    receivingResidual E Q label σ z (x + gridTorsionEmbed I N a) j =
      receivingResidual E Q label σ z x j + receivingPoints E σ (label (a j)) := by
  have hx : (x + gridTorsionEmbed I N a).1 = x.1 := by
    change x.1 + 0 = x.1
    exact add_zero _
  unfold receivingResidual
  rw [gridBlock_translate, map_add, hx]
  abel

theorem residual_bad_iff [Fintype I] (x : Fin k → FullGrid I N)
    (a : Fin k × Option I → I → ZMod N) (j : Fin k × Option I) (B : Finset (A.pointsOver L)) :
    E.project (Over.mk (fieldSpecMap K L))
      (receivingResidual E Q label σ z ((x + orderedTorsionEmbed I N k a) j.1) j.2) ∈ B ↔
    a j ∈ receivingBad E label σ (receivingResidual E Q label σ z (x j.1) j.2) B := by
  classical
  simp only [receivingBad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_of_eq (congrArg (fun w => E.project (Over.mk (fieldSpecMap K L)) w ∈ B)
    (residual_translate E Q label σ z (x j.1) (fun i => a (j.1,i)) j.2))

end
end Q484.Division
