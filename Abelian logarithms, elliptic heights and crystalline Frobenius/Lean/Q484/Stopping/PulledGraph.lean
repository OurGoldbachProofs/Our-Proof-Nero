import Q484.Stopping.MovedCoordinates

namespace Q484.Stopping

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {W B : Submodule K V}

theorem splitCoordinates_left (h : IsCompl W B) (x : W) :
    splitCoordinates h x.val = (x, 0) := by
  apply (splitCoordinates h).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change x.val = x.val + (0 : V)
  exact (add_zero _).symm

theorem pulledGraph_complement (h : IsCompl W B) (f : B →ₗ[K] W) :
    IsCompl W (pulledGraph h f) := by
  constructor
  · apply disjoint_iff.mpr
    apply bot_unique
    intro x hx
    obtain ⟨hw, hg⟩ := Submodule.mem_inf.mp hx
    change splitCoordinates h x ∈ LinearMap.ker (graphProjection f) at hg
    rw [splitCoordinates_left h (⟨x, hw⟩ : W), graph_mem] at hg
    change (⟨x, hw⟩ : W) = f 0 at hg
    rw [map_zero] at hg
    exact congrArg Subtype.val hg
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    let a : W := graphProjection f (splitCoordinates h x)
    refine Submodule.mem_sup.mpr ⟨a.val, a.property, x - a.val, ?_, by abel⟩
    change graphProjection f (splitCoordinates h (x - a.val)) = 0
    rw [map_sub, splitCoordinates_left, map_sub]
    change a - (a - f 0) = 0
    rw [map_zero, sub_zero, sub_self]

end Q484.Stopping
