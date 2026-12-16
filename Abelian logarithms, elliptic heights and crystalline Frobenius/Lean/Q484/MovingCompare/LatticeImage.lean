import Q484.MovingCompare.LatticeDivide
import Q484.MovingCompare.LatticeSurj
import Q484.Tensor.Index

namespace Q484.MovingCompare
open Q484.Stopping Q484.Tensor
open scoped Classical
set_option maxHeartbeats 1000000

variable {ι : Type} {W : Submodule ℚ (ι → ℚ)} {N w : ℕ} [NeZero N]

theorem lattice_repr_mod (v : Module.Basis (Fin w) ℤ (lattice W))
    (x y : lattice W) (h : reduceIntegral N x.val = reduceIntegral N y.val) (j : Fin w) :
    (v.repr x j : ZMod N) = (v.repr y j : ZMod N) := by
  have hx : reduceIntegral N (x-y).val = 0 := by
    change reduceIntegral N (x.val-y.val) = 0
    rw [map_sub,h,sub_self]
  obtain ⟨z,hz⟩ := lattice_divide (NeZero.pos N) (x-y) hx
  have he := congrArg (fun a => v.repr a j) hz
  change v.repr (x-y) j = v.repr ((N:ℤ) • z) j at he
  rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at he
  apply sub_eq_zero.mp
  rw [← Int.cast_sub,he]
  simp

theorem latticeLift_repr (v : Module.Basis (Fin w) ℤ (lattice W))
    (a : Fin w → ZMod N) (j : Fin w) :
    v.repr (latticeLift v a) j = ((a j).val:ℤ) := by
  simp [latticeLift,map_sum,Module.Basis.repr_self,
    Finsupp.single_apply]

noncomputable def latticeImageEquiv (N : ℕ) [NeZero N]
    (v : Module.Basis (Fin w) ℤ (lattice W)) :
    (Fin w → ZMod N) ≃ ↥((lattice W).toAddSubgroup.map (reduceIntegral N)) := by
  let f : (Fin w → ZMod N) → ↥((lattice W).toAddSubgroup.map (reduceIntegral N)) :=
    fun a => ⟨reduceIntegral N (latticeLift v a).val,
      (latticeLift v a).val,(latticeLift v a).property,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    funext j
    have he := lattice_repr_mod (N := N) v (latticeLift v a) (latticeLift v b)
      (congrArg Subtype.val h) j
    rw [latticeLift_repr,latticeLift_repr] at he
    simpa using he
  · rintro ⟨y,x,hx,rfl⟩
    obtain ⟨a,ha⟩ := lattice_surj N v ⟨x,hx⟩
    exact ⟨a,Subtype.ext ha⟩

theorem lattice_intersection_count [Fintype ι] (S : AddSubgroup (ι → ZMod N))
    (v : Module.Basis (Fin w) ℤ (lattice W)) :
    let T := (lattice W).toAddSubgroup.map (reduceIntegral N)
    S.index * Nat.card ↥(S ⊓ T) = (S ⊔ T).index * N^w := by
  intro T
  rw [intersection_frequencies, Nat.card_congr (latticeImageEquiv N v).symm,grid_card]

end Q484.MovingCompare

