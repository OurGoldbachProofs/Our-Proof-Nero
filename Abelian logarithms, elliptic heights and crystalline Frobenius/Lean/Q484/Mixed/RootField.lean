import Q484.Mixed.Divisible
import Q484.Mixed.Etale

namespace Q484.Mixed

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

/-- A single extension contains all coordinates of a division tuple.
K may already be the field of the abelian division point and μ_N. -/
theorem root_field (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {N t : ℕ} (hN : 0 < N) (a : Fin t → Kˣ) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ Module.finrank K M ≤ N ^ t ∧
      ∃ x : Fin t → Mˣ, ∀ i, x i ^ N = Units.map (algebraMap K M).toMonoidHom (a i) := by
  choose y hy using fun i => unit_pow_onto N hN (Units.map (algebraMap K L).toMonoidHom (a i))
  have eq (i : Fin t) : (y i : L) ^ N = algebraMap K L (a i : K) := by
    exact (map_pow (Units.coeHom L) (y i) N).symm.trans (congrArg Units.val (hy i))
  let M := IntermediateField.adjoin K (Set.range (fun i => (y i : L)))
  obtain ⟨fin, degree⟩ := adjoin_nthRoots_degree hN (fun i => (a i : K))
    (fun i => (y i : L)) eq
  let r (i : Fin t) : M := ⟨y i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have nz (i : Fin t) : r i ≠ 0 := by
    intro h
    exact (y i).ne_zero (congrArg (fun z : M => (z : L)) h)
  refine ⟨M, fin, degree, fun i => Units.mk0 (r i) (nz i), ?_⟩
  intro i
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply Subtype.ext
  exact (map_pow M.val (r i) N).trans (eq i)

end Q484.Mixed
