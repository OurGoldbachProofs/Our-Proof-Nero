import Mathlib
open scoped ComplexConjugate InnerProductSpace
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem eigen_eq_of_inner_ne (U : H →ₗᵢ[ℂ] H) {a b : ℂ} {x y : H}
    (ha : U x = a • x) (hb : U y = b • y) (hne : inner ℂ x y ≠ 0) : a = b := by
  have aux : ∀ z : H, ∀ c : ℂ, U z = c • z → inner ℂ x z ≠ 0 → conj a * c = 1 := by
    intro z c hz h
    apply mul_right_cancel₀ h
    rw [one_mul,mul_assoc,← inner_smul_right,← inner_smul_left,← ha,← hz,U.inner_map_map]
  have hx : x ≠ 0 := by rintro rfl; simp at hne
  have eq := aux x a ha (mt inner_self_eq_zero.mp hx)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one eq) (eq.trans (aux y b hb hne).symm)

theorem countable_eigenvalues [TopologicalSpace.SeparableSpace H] (U : H →ₗᵢ[ℂ] H) :
    Set.Countable {z : ℂ | ∃ x : H, x ≠ 0 ∧ U x = z • x} := by
  let E := {z : ℂ | ∃ x : H, x ≠ 0 ∧ U x = z • x}
  choose v hv he using fun z : E => z.property
  have sep : ∀ i j, inner ℂ (v i) (v j) ≠ 0 → i = j :=
    fun i j h => Subtype.ext (eigen_eq_of_inner_ne U (he i) (he j) h)
  have nz (i : E) : inner ℂ (v i) (v i) ≠ 0 := mt inner_self_eq_zero.mp (hv i)
  have inj : Function.Injective v := fun i j h => sep i j (h ▸ nz i)
  have hd : IsDiscrete (Set.range v) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨{x | inner ℂ (v i) x ≠ 0},isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const,?_⟩
    ext x
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_range,Set.mem_singleton_iff]
    grind
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  letI : Countable (Set.range v) := hc.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable (f := Set.rangeFactorization v)
    (fun i j hij => inj (congrArg Subtype.val hij)))
#print axioms countable_eigenvalues
end Sym.Average
