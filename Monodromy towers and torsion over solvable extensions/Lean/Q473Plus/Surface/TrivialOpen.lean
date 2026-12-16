import Q473Plus.Surface.BracketNakayama
import Q473Plus.Surface.SquareDown

namespace Q473Plus.Surface
open Q473Plus.Exact Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

def quotientTrivial (T : Submodule ℤ_[p] (Fin 4 → ℤ_[p])) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]) where
  carrier := {g | ∀ X, g.valᵀ *ᵥ X - X ∈ T}
  one_mem' := by intro X; simp
  mul_mem' := by
    intro g h hg hh X
    rw [Units.val_mul,transpose_mul,← mulVec_mulVec]
    simpa only [sub_add_sub_cancel] using T.add_mem (hh (g.valᵀ *ᵥ X)) (hg X)
  inv_mem' := by
    intro g hg X
    have h := hg ((g⁻¹).valᵀ *ᵥ X)
    rw [mulVec_mulVec,← transpose_mul,Units.inv_mul,transpose_one,one_mulVec] at h
    simpa only [neg_sub] using T.neg_mem h

theorem quotientTrivial_iff (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (T : Submodule ℤ_[p] (Fin 4 → ℤ_[p])) :
    H ≤ quotientTrivial T ↔ integralCoinvariants H 0 ≤ T := by
  rw [integralCoinvariants,differenceLattice,iSup_le_iff]
  constructor
  · rintro sub i _ ⟨X,rfl⟩
    exact sub i.val.property X
  · intro images g hg X
    let i : Subgroup.derivedSeries H 0 := ⟨⟨g,hg⟩,Subgroup.mem_top _⟩
    exact images i (LinearMap.mem_range_self _ X)

theorem trans_continuous (p : ℕ) [Fact p.Prime] :
    Continuous (fun z : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] × (Fin 4 → ℤ_[p]) =>
      z.1.valᵀ *ᵥ z.2 - z.2) := by
  apply continuous_pi
  intro i
  simp only [Pi.sub_apply,mulVec,dotProduct,transpose_apply]
  apply Continuous.sub _ ((continuous_apply i).comp continuous_snd)
  apply continuous_finsetSum
  intro j _
  exact ((Units.continuous_val.comp continuous_fst).matrix_elem j i).mul
    ((continuous_apply j).comp continuous_snd)

theorem finite_lattice_open (T : Submodule ℤ_[p] (Fin 4 → ℤ_[p]))
    (fin : T.toAddSubgroup.index ≠ 0) : IsOpen (T : Set (Fin 4 → ℤ_[p])) := by
  letI : T.toAddSubgroup.FiniteIndex := ⟨fin⟩
  have fg : T.FG := IsNoetherian.noetherian _
  have closed : IsClosed (T : Set (Fin 4 → ℤ_[p])) := (Submodule.isCompact_of_fg fg).isClosed
  exact T.toAddSubgroup.isOpen_of_isClosed_of_finiteIndex closed


theorem uniform_open {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] (H : Subgroup G)
    (f : G × X → Y) (ct : Continuous f) (T : Set Y) (op : IsOpen T)
    (mem : ∀ g, g ∈ H ↔ ∀ x, f (g,x) ∈ T) : IsOpen (H : Set G) := by
  have sub : ({1} : Set G) ×ˢ (Set.univ : Set X) ⊆ f ⁻¹' T := by
    rintro ⟨g,x⟩ ⟨h,_⟩
    change g = 1 at h
    subst g
    exact (mem 1).mp H.one_mem x
  obtain ⟨u,v,ou,_,hu,hv,incl⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (op.preimage ct) sub
  apply H.isOpen_of_mem_nhds (g := 1)
  filter_upwards [ou.mem_nhds (hu (Set.mem_singleton _))] with g hg
  exact (mem g).mpr fun x => incl (show (g,x) ∈ u ×ˢ v from ⟨hg,hv (Set.mem_univ _)⟩)

theorem quotientTrivial_open (T : Submodule ℤ_[p] (Fin 4 → ℤ_[p]))
    (fin : T.toAddSubgroup.index ≠ 0) :
    IsOpen (quotientTrivial T : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) :=
  uniform_open (quotientTrivial T)
    (fun z : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] × (Fin 4 → ℤ_[p]) =>
      z.1.valᵀ *ᵥ z.2 - z.2) (trans_continuous p) _ (finite_lattice_open T fin) (fun _ => Iff.rfl)

end Q473Plus.Surface
