import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry Filter Topology

namespace Q484.Geometry
universe v
variable {K L : Type v} [Field K] [Field L] [Algebra K L]

/-- Push the ultrafilter to the underlying scheme. Any affine neighborhood
of a limit of its supports contains the supports on a large set. -/
theorem exists_ultra_affine (A : Over (Spec (.of K))) [IsProper A.hom]
    (u : Ultrafilter (Over.mk (fieldSpecMap K L) ⟶ A)) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧
      ∀ᶠ x in (u : Filter (Over.mk (fieldSpecMap K L) ⟶ A)), x.left (⊥ : PrimeSpectrum L) ∈ U := by
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  let f : (Over.mk (fieldSpecMap K L) ⟶ A) → A.left :=
    fun x => x.left (⊥ : PrimeSpectrum L)
  let w := u.map f
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show w.lim ∈ (⊤ : A.left.Opens) from trivial)
  refine ⟨U, hU, ?_⟩
  have ht : Tendsto f (u : Filter _) (𝓝 w.lim) := w.le_nhds_lim
  exact ht (U.isOpen.mem_nhds hx)

end Q484.Geometry
