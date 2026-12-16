import Q484.Crystal.FrobParameter
import Q484.Crystal.SliceGeneric
import Q484.Crystal.WeierstrassJ

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
    {p : ℕ} [Fact p.Prime] [CharP k p]

theorem transcendental_root_inseparable (x : L) (hx : Transcendental k x)
    {a : ℕ} (ha : 0 < a) {y : L} (hy : y ^ (p ^ a) = x) :
    ¬ IsSeparable (IntermediateField.adjoin k {x}) y := by
  intro hsep
  let F := IntermediateField.adjoin k {x}
  let z : F := ⟨x,IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  have hdeg : (minpoly F y).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨a,z,hy.symm⟩
  change (minpoly F y).Separable at hsep
  rw [hsep.natSepDegree_eq_natDegree,minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨u,rfl⟩ := hdeg
  rw [← map_pow] at hy
  have hun : u ^ (p ^ a) = z := (algebraMap F L).injective hy
  let e := RatFunc.algEquivOfTranscendental x hx
  apply ratFunc_pow_ne_X (e.symm u) (one_lt_pow₀ (Fact.out : p.Prime).one_lt (ne_of_gt ha))
  rw [← map_pow,hun]
  exact e.symm_apply_eq.mpr (Subtype.ext (RatFunc.algEquivOfTranscendental_X x hx).symm)

theorem twist_cannot_descend (x : L) (hx : Transcendental k x)
    {a : ℕ} (ha : 0 < a) (W : WeierstrassCurve L) [W.IsElliptic]
    (hy : W.j ^ (p ^ a) = x)
    (F : IntermediateField (IntermediateField.adjoin k {x}) L)
    (sep : ∀ u : F, IsSeparable (IntermediateField.adjoin k {x}) (u : L))
    (T : WeierstrassCurve F) [T.IsElliptic] (e : VariableChange L)
    (h : e • T.map (algebraMap F L) = W) : False := by
  apply transcendental_root_inseparable x hx ha hy
  rw [← j_eq_of_change _ _ e h,map_j]
  exact sep T.j

end Q484.Crystal

