import Q473Plus.Exact.AtomSum
namespace Q473Plus.Exact
open Module
variable {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A] [LieAlgebra.IsSemisimple K A]
    [Fintype (SimpleIndex K A)]

noncomputable def atomScale (a : SimpleIndex K A → K) : Module.End K A :=
  ∑ i, a i • atomProj i

theorem atom_scale_apply (a : SimpleIndex K A → K) (x : A) :
    atomScale a x = ∑ i, a i • atomProj i x := by
  simp [atomScale,LinearMap.sum_apply]

theorem atom_scale_diag (a : SimpleIndex K A → K) (i : SimpleIndex K A) (x : A) :
    atomProj i (atomScale a x) = a i • atomProj i x := by
  have mem (j : SimpleIndex K A) : atomProj j x ∈ j.val :=
    (j.val.toSubmodule.projectionOnto _ (atom_compl j) x).property
  rw [atom_scale_apply,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,atom_left i (mem i)]
  · intro j _ h
    rw [map_smul,atom_other (Ne.symm h) (mem j),smul_zero]
  · simp

theorem atom_scale_mul (a b : SimpleIndex K A → K) (x : A) :
    atomScale a (atomScale b x) = atomScale (a*b) x := by
  rw [atom_scale_apply,atom_scale_apply (a*b)]
  simp only [atom_scale_diag,Pi.mul_apply,mul_smul]

theorem atom_scale_ad (a : SimpleIndex K A → K) (x y : A) :
    atomScale a ⁅x,y⁆ = ⁅x,atomScale a y⁆ := by
  rw [atom_scale_apply,atom_scale_apply a y]
  simp only [atom_ad,lie_sum,lie_smul]

theorem atom_scale_bracket (a : SimpleIndex K A → K) (x y : A) :
    ⁅atomScale a x,atomScale a y⁆ = atomScale a (atomScale a ⁅x,y⁆) := by
  rw [← atom_scale_ad,← lie_skew,← atom_scale_ad,← map_neg,lie_skew]
end Q473Plus.Exact
