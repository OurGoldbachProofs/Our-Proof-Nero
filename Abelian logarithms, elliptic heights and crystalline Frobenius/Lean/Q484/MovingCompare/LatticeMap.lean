import Q484.MovingCompare.LatticeImage
import Q484.Criterion.FrequencyRegisters

namespace Q484.MovingCompare
open Q484.Stopping Q484.Tensor Q484.Upper

variable {ι : Type} {W : Submodule ℚ (ι → ℚ)} {w : ℕ}
set_option maxHeartbeats 1600000

theorem lattice_map_repr (N : ℕ) [NeZero N]
    (v : Module.Basis (Fin w) ℤ (lattice W)) (x : lattice W) :
    reduceIntegral N (latticeLift v (fun j => (v.repr x j : ZMod N))).val =
      reduceIntegral N x.val := by
  obtain ⟨a,ha⟩ := lattice_surj N v x
  have h : a = fun j => (v.repr x j : ZMod N) := by
    funext j
    have he := lattice_repr_mod v (latticeLift v a) x ha j
    rw [latticeLift_repr] at he
    simpa using he
  rw [← h]
  exact ha

noncomputable def latticeMap (N : ℕ) [NeZero N]
    (v : Module.Basis (Fin w) ℤ (lattice W)) : (Fin w → ZMod N) →+ (ι → ZMod N) where
  toFun a := reduceIntegral N (latticeLift v a).val
  map_zero' := by simp [latticeLift]
  map_add' a b := by
    have h := lattice_map_repr N v (latticeLift v a + latticeLift v b)
    have h' : (fun j => (v.repr (latticeLift v a + latticeLift v b) j : ZMod N)) = a+b := by
      funext j
      simp [latticeLift_repr]
    rw [h'] at h
    refine h.trans ?_
    exact map_add (reduceIntegral N) _ _

theorem latticeMap_range (N : ℕ) [NeZero N]
    (v : Module.Basis (Fin w) ℤ (lattice W)) :
    (latticeMap N v).range = (lattice W).toAddSubgroup.map (reduceIntegral N) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,(latticeLift v a).property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact lattice_surj N v ⟨y,hy⟩

theorem lattice_budget {N : ℕ} [NeZero N] (S : AddSubgroup (ι → ZMod N))
    (v : Module.Basis (Fin w) ℤ (lattice W)) :
    FrequencyBudget S (latticeMap N v).range
      (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index := by
  rw [latticeMap_range]
  exact ⟨le_rfl,(intersection_frequencies _ _).ge,(intersection_index_mul _ _).le⟩

end Q484.MovingCompare

