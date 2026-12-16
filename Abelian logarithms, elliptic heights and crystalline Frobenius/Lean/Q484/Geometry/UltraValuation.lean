import Mathlib

namespace Q484.Geometry
open Filter
noncomputable section
variable {I : Type} (u : Ultrafilter I) (K : Type) [NontriviallyNormedField K]

abbrev UltraField := Germ (u : Filter I) K

/-- A class is finite if one representative is bounded on a large set. -/
private def finiteClass (a : UltraField u K) : Prop :=
  ∃ f : I → K, (↑f : UltraField u K) = a ∧ ∃ R : ℝ, ∀ᶠ i in (u : Filter I), ‖f i‖ ≤ R

def boundedRing : ValuationSubring (UltraField u K) where
  carrier := {a | finiteClass u K a}
  zero_mem' := ⟨fun _ => 0, rfl, 0, Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨fun _ => 1, rfl, 1, Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,R,hR⟩ ⟨g,rfl,S,hS⟩
    refine ⟨fun i => f i + g i, rfl, R + S, ?_⟩
    filter_upwards [hR,hS] with i hi hj
    exact (norm_add_le _ _).trans (add_le_add hi hj)
  neg_mem' := by
    rintro _ ⟨f,rfl,R,hR⟩
    refine ⟨fun i => -f i, rfl, R, ?_⟩
    filter_upwards [hR] with i hi
    simpa using hi
  mul_mem' := by
    rintro _ _ ⟨f,rfl,R,hR⟩ ⟨g,rfl,S,hS⟩
    refine ⟨fun i => f i * g i, rfl, R * S, ?_⟩
    filter_upwards [hR,hS] with i hi hj
    rw [norm_mul]
    exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)
  mem_or_inv_mem' := by
    intro a
    induction a using Germ.inductionOn with
    | _ f =>
      by_cases h : ∀ᶠ i in (u : Filter I), ‖f i‖ ≤ 1
      · exact Or.inl ⟨f,rfl,1,h⟩
      · refine Or.inr ⟨fun i => (f i)⁻¹,rfl,1,?_⟩
        filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.mp hi).le

theorem mem_boundedRing_iff (f : I → K) :
    (↑f : UltraField u K) ∈ boundedRing u K ↔
      ∃ R : ℝ, ∀ᶠ i in (u : Filter I), ‖f i‖ ≤ R := by
  constructor
  · rintro ⟨g, he, R, hR⟩
    refine ⟨R, ?_⟩
    filter_upwards [Germ.coe_eq.mp he, hR] with i hi h
    exact hi ▸ h
  · exact fun h => ⟨f,rfl,h⟩

def constantHom : K →+* boundedRing u K where
  toFun a := ⟨↑(fun _ : I => a), (mem_boundedRing_iff u K _).mpr
    ⟨‖a‖, Eventually.of_forall fun _ => le_rfl⟩⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem constantHom_apply (a : K) :
    (constantHom u K a : UltraField u K) = (↑(fun _ : I => a) : UltraField u K) := rfl

instance boundedAlgebra : Algebra K (boundedRing u K) := (constantHom u K).toAlgebra

end
end Q484.Geometry
