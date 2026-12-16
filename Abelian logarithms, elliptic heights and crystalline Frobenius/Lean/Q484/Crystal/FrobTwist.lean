import Q484.Crystal.FrobWeierstrass
import Q484.Crystal.FrobRelative

namespace Q484.Crystal
open WeierstrassCurve Polynomial
open Affine

variable {k M : Type*} [Field k] [Field M] [Algebra k M] (W : Affine k)

theorem frob_weierstrass_relative {T : Type*} [Field T] [Algebra k T]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p]
    [Algebra M W.FunctionField] [IsScalarTower k M W.FunctionField]
    [Module.Finite M W.FunctionField]
    (σ : T ≃+* W.FunctionField)
    (hσ : ∀ a : k, σ (algebraMap k T a) =
      algebraMap k W.FunctionField ((frobeniusEquiv k p).symm a))
    (h : ¬ Algebra.IsSeparable M W.FunctionField) :
    ∃! φ : M →ₐ[k] T, ∀ x, σ (φ x) ^ p = algebraMap M W.FunctionField x :=
  frob_relative_extraction p σ hσ (frob_weierstrass_finrank W p) h

noncomputable def curveCoeffEquiv (e : k ≃+* k) :
    W.CoordinateRing ≃+* (W.map e.toRingHom).CoordinateRing := by
  refine RingEquiv.ofBijective (CoordinateRing.map W e.toRingHom)
    ⟨CoordinateRing.map_injective e.injective, ?_⟩
  intro z
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have back (u : k[X]) : (u.map e.symm.toRingHom).map e.toRingHom = u := by
    ext i
    rw [coeff_map, coeff_map]
    exact e.apply_symm_apply _
  refine ⟨a.map e.symm.toRingHom • (1 : W.CoordinateRing) +
    b.map e.symm.toRingHom • CoordinateRing.mk W X, ?_⟩
  simp only [map_add, CoordinateRing.map_smul, map_one, CoordinateRing.map_mk, map_X, back]

theorem curveCoeffEquiv_constant (e : k ≃+* k) (a : k) :
    curveCoeffEquiv W e (algebraMap k W.CoordinateRing a) =
      algebraMap k (W.map e.toRingHom).CoordinateRing (e a) := by
  rw [IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,
    IsScalarTower.algebraMap_apply k k[X] (W.map e.toRingHom).CoordinateRing]
  change CoordinateRing.map W e.toRingHom (algebraMap k[X] W.CoordinateRing (C a)) =
    algebraMap k[X] (W.map e.toRingHom).CoordinateRing (C (e a))
  have h := CoordinateRing.map_smul (W' := W) e.toRingHom (C a) 1
  rw [map_C, map_one, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h
  exact h

noncomputable def curveFieldEquiv (e : k ≃+* k) :
    W.FunctionField ≃+* (W.map e.toRingHom).FunctionField :=
  IsFractionRing.ringEquivOfRingEquiv (curveCoeffEquiv W e)

theorem curveFieldEquiv_constant (e : k ≃+* k) (a : k) :
    curveFieldEquiv W e (algebraMap k W.FunctionField a) =
      algebraMap k (W.map e.toRingHom).FunctionField (e a) := by
  rw [IsScalarTower.algebraMap_apply k W.CoordinateRing W.FunctionField,
    IsScalarTower.algebraMap_apply k (W.map e.toRingHom).CoordinateRing
      (W.map e.toRingHom).FunctionField, curveFieldEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, curveCoeffEquiv_constant]

theorem frob_weierstrass_twist (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP W.FunctionField p] [Algebra M W.FunctionField] [IsScalarTower k M W.FunctionField]
    [Module.Finite M W.FunctionField] (h : ¬ Algebra.IsSeparable M W.FunctionField) :
    ∃! φ : M →ₐ[k] (W.map (frobeniusEquiv k p).toRingHom).FunctionField,
      ∀ x, (curveFieldEquiv W (frobeniusEquiv k p)).symm (φ x) ^ p =
        algebraMap M W.FunctionField x := by
  refine frob_weierstrass_relative W p _ ?_ h
  intro a
  rw [RingEquiv.symm_apply_eq, curveFieldEquiv_constant, RingEquiv.apply_symm_apply]

end Q484.Crystal
