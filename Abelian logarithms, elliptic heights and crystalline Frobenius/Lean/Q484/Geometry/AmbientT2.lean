import Q484.Geometry.AmbientGroup

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

attribute [local instance] fieldPointTopology sectionAlgebra VectorExtension.ambientTopology

variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]

/-- In a common affine neighbourhood, distinct points give different
evaluations. Outside that neighbourhood the open domain already separates. -/
theorem fieldPoint_singleton_closed (A : Over (Spec (.of K)))
    (x : Over.mk (fieldSpecMap K L) ⟶ A) : IsClosed ({x} : Set _) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show y.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens) from trivial)
  by_cases hx : x.left (⊥ : PrimeSpectrum L) ∈ U
  · have hne : ∃ a, ambientEval U y hyU a ≠ ambientEval U x hx a := by
      by_contra! h
      have he : ambientEval U y hyU = ambientEval U x hx := AlgHom.ext h
      apply hy
      change y = x
      apply Over.OverMorphism.ext
      exact (ambientEval_fromSpec U y hyU hU).symm.trans
        (by rw [he, ambientEval_fromSpec U x hx hU])
    obtain ⟨a,ha⟩ := hne
    have ho := fieldPoint_isOpen (A := A) (L := L) U a
      ({sectionValue U a x.left hx} : Set L)ᶜ isClosed_singleton.isOpen_compl
    refine mem_of_superset (ho.mem_nhds (show y ∈ _ from ⟨hyU, ha⟩)) ?_
    rintro z ⟨hz, hn⟩ (rfl : z = x)
    exact hn rfl
  · refine mem_of_superset
      ((fieldPoint_domain_open (A := A) (L := L) U).mem_nhds hyU) ?_
    rintro z hz (rfl : z = x)
    exact hx hz

theorem VectorExtension.ambientT2Space {A : AbelianVariety K} (E : VectorExtension A) :
    T2Space (E.ambientPoints L) := by
  have := E.ambientTopologicalAddGroup L
  have h0 : IsClosed ({0} : Set (E.ambientPoints L)) :=
    fieldPoint_singleton_closed L E.total (0 : E.ambientPoints L).toMul
  rw [t2_iff_isClosed_diagonal]
  have he : Set.diagonal (E.ambientPoints L) =
      (fun z : E.ambientPoints L × E.ambientPoints L => z.1 - z.2) ⁻¹' {0} := by
    ext z
    exact sub_eq_zero.symm
  rw [he]
  exact h0.preimage (continuous_fst.sub continuous_snd)

end Q484.Geometry
