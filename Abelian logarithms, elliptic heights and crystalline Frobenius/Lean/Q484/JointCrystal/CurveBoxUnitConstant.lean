import Q484.JointCrystal.CurveBoxPrincipalUnit

namespace Q484.JointCrystal
open Polynomial WeierstrassCurve.Affine.CoordinateRing
open scoped nonZeroDivisors
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

theorem curveBoxUnitConstant (W : WeierstrassCurve.Affine K) (c : W.CoordinateRing)
    (hu : IsUnit c) : ∃ k : K, k ≠ 0 ∧ c = algebraMap K W.CoordinateRing k := by
  obtain ⟨p,q,he⟩ := exists_smul_basis_eq c
  have hd := degree_eq_zero_of_isUnit (hu.map (Algebra.norm K[X]))
  rw [← he,degree_norm_smul_basis] at hd
  obtain ⟨hp,hq⟩ := max_le_iff.mp hd.le
  have hzero : q = 0 := by
    by_contra hn
    rw [degree_eq_natDegree hn,two_smul] at hq
    have h : q.natDegree + q.natDegree + 3 ≤ 0 := by exact_mod_cast hq
    omega
  rw [hzero,zero_smul,add_zero,Algebra.smul_def,mul_one] at he
  have nd : p.natDegree = 0 := by
    by_cases hn : p = 0
    · simp [hn]
    rw [degree_eq_natDegree hn,two_smul] at hp
    have h : p.natDegree + p.natDegree ≤ 0 := by exact_mod_cast hp
    omega
  have eq : c = algebraMap K W.CoordinateRing (p.coeff 0) := by
    rw [← he,IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
    exact congrArg (algebraMap K[X] W.CoordinateRing) (eq_C_of_natDegree_eq_zero nd)
  exact ⟨p.coeff 0,fun h => hu.ne_zero (by rw [eq,h,map_zero]),eq⟩

theorem curveBoxUnitSpanConstant (W : WeierstrassCurve.Affine K) (c : W.FunctionField)
    (hu : FractionalIdeal.spanSingleton W.CoordinateRing⁰ c = 1) :
    ∃ k : K, k ≠ 0 ∧ c = algebraMap K W.FunctionField k := by
  obtain ⟨u,he⟩ := curveBoxPrincipalUnit c hu
  obtain ⟨k,hk,eq⟩ := curveBoxUnitConstant W _ u.isUnit
  refine ⟨k,hk,?_⟩
  rw [← he,eq,
    IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]

end Q484.JointCrystal
