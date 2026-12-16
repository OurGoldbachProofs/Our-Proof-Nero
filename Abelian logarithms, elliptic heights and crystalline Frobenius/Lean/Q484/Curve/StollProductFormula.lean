import Q484.Curve.StollPrincipal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain TopologicalSpace Module
open scoped WithZero
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

def stollSections (D : Pts →₀ ℤ) : Submodule k F where
  carrier := {a | ∀ x : (fieldSource k ⟶ C), (stollPrime (irr x)).valuation F a ≤ WithZero.exp (D x)}
  zero_mem' := by intro x; rw [map_zero]; exact zero_le
  add_mem' := by
    intro a b ha hb x
    exact (ValuationClass.map_add_le_max ((stollPrime (irr x)).valuation F) a b).trans
      (max_le (ha x) (hb x))
  smul_mem' := by
    intro c a ha x
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply k (stollStalk C x) F,map_mul]
    exact (mul_le_mul_of_nonneg_right ((stollPrime (irr x)).valuation_le_one (K := F)
      (algebraMap k (stollStalk C x) c)) zero_le).trans (by simpa using ha x)

include hxC in
theorem stollSections_mem (D : Pts →₀ ℤ) (r : Fˣ) :
    r.val ∈ stollSections C π irr D ↔ ∀ x, 0 ≤ D x + stollPrincipal C hxC π irr r x := by
  apply forall_congr'
  intro x
  change (stollPrime (irr x)).valuation F r.val ≤ WithZero.exp (D x) ↔
    0 ≤ D x + -WithZero.log ((stollPrime (irr x)).valuation F r.val)
  rw [← WithZero.log_le_iff_le_exp (by simp)]
  omega

theorem stollSections_principal_finrank (r : Fˣ) :
    finrank k (stollSections C π irr (stollPrincipal C hxC π irr r)) =
      finrank k (stollSections C π irr 0) := by
  let f : F →ₗ[k] F := LinearMap.mul k F r.val
  have hi : Function.Injective f := mul_right_injective₀ r.ne_zero
  have mem (a : F) : a ∈ stollSections C π irr (stollPrincipal C hxC π irr r) ↔
      f a ∈ stollSections C π irr 0 := by
    by_cases h : a = 0
    · simp [h]
    let u := Units.mk0 a h
    change u.val ∈ _ ↔ (r*u).val ∈ _
    rw [stollSections_mem C hxC,stollSections_mem C hxC,stollPrincipal_mul]
    simp
  have eq : (stollSections C π irr (stollPrincipal C hxC π irr r)).map f =
      stollSections C π irr 0 := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (mem a).mp ha
    · intro hy
      have h : f (r.val⁻¹*y) = y := by
        change r.val * (r.val⁻¹*y) = y
        rw [mul_inv_cancel_left₀ r.ne_zero]
      exact ⟨_,(mem _).mpr (by rw [h]; exact hy),h⟩
  rw [← eq]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq

private theorem bounded_degree_zero {G : Type*} [Group G] (d : G → ℤ)
    (add : ∀ a b, d (a*b) = d a + d b) (B : ℤ) (bound : ∀ a, d a ≤ B)
    (a : G) : d a = 0 := by
  have hz : d 1 = 0 := by have h := add 1 1; rw [one_mul] at h; omega
  have neg (x : G) : d x ≤ 0 := by
    by_contra! h
    have le (n : ℕ) : (n : ℤ) ≤ d (x^n) := by
      induction n with
      | zero => simp [hz]
      | succ n ih => rw [pow_succ,add,Nat.cast_succ]; omega
    have hb := (le (B.toNat+1)).trans (bound _)
    omega
  have h := add a a⁻¹
  rw [mul_inv_cancel,hz] at h
  have := neg a
  have := neg a⁻¹
  omega

include hxC in
theorem stollPrincipal_productFormula_existence
    (emptySection : ∃ D, stollSections C π irr D = ⊥)
    (existsSection : ∃ B : ℤ, ∀ D, B ≤ stollDegree D → stollSections C π irr D ≠ ⊥)
    (r : Fˣ) : stollDegree (stollPrincipal C hxC π irr r) = 0 := by
  obtain ⟨D,hD⟩ := emptySection
  obtain ⟨B,hB⟩ := existsSection
  refine bounded_degree_zero (fun a => stollDegree (stollPrincipal C hxC π irr a))
    (fun a b => by rw [stollPrincipal_mul,map_add]) (B - stollDegree D) ?_ r
  intro a
  by_contra! h
  apply hB (D + stollPrincipal C hxC π irr a) (by rw [map_add]; omega)
  apply eq_bot_iff.mpr
  intro b hb
  by_cases hz : b = 0
  · simp [hz]
  let u := Units.mk0 b hz
  have hu : u.val ∈ stollSections C π irr (D + stollPrincipal C hxC π irr a) := hb
  have hm : (a*u).val ∈ stollSections C π irr D := by
    rw [stollSections_mem C hxC] at hu ⊢
    rw [stollPrincipal_mul]
    simpa only [Finsupp.add_apply,add_assoc] using hu
  rw [hD,Submodule.mem_bot] at hm
  exact ((a*u).ne_zero hm).elim

include hxC in
theorem stollPrincipal_productFormula_growth
    (growth : ∃ B : ℤ, ∀ D, B ≤ stollDegree D →
      finrank k (stollSections C π irr 0) < finrank k (stollSections C π irr D))
    (r : Fˣ) : stollDegree (stollPrincipal C hxC π irr r) = 0 := by
  obtain ⟨B,hB⟩ := growth
  refine bounded_degree_zero (fun a => stollDegree (stollPrincipal C hxC π irr a))
    (fun a b => by rw [stollPrincipal_mul,map_add]) B ?_ r
  intro a
  by_contra! h
  have ht := hB _ h.le
  rw [stollSections_principal_finrank] at ht
  exact (lt_irrefl _ ht)

include hxC in
theorem stollPrincipal_productFormula
    (rr : ∃ g : ℤ, ∀ D, stollDegree D + 1 - g ≤ (finrank k (stollSections C π irr D) : ℤ))
    (r : Fˣ) : stollDegree (stollPrincipal C hxC π irr r) = 0 := by
  obtain ⟨g,hg⟩ := rr
  refine stollPrincipal_productFormula_growth C hxC π irr
    ⟨(finrank k (stollSections C π irr 0) : ℤ) + g, ?_⟩ r
  intro D hD
  have h := hg D
  omega

end
end Q484.Curve
