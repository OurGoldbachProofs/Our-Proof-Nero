import Q484.Crystal.TraceSimple

namespace Q484.Crystal
open IntermediateField Module
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

def traceFiltration (R : Submodule L U) (coeff : ℤ → U →ₗ[L] L)
    (n : ℕ) : Submodule L U where
  carrier := {u | u ∈ R ∧ ∀ i : ℤ, i < -(n : ℤ) → coeff i u = 0}
  zero_mem' := ⟨R.zero_mem, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    exact ⟨R.add_mem hx hy,fun i hi => by rw [map_add,h i hi,h' i hi,add_zero]⟩
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    exact ⟨R.smul_mem a hx,fun i hi => by rw [map_smul,h i hi,smul_zero]⟩

theorem trace_drop (R : Submodule L U) (coeff : ℤ → U →ₗ[L] L) (n : ℕ) (u : U)
    (hu : u ∈ traceFiltration R coeff (n + 1)) (hz : coeff (-((n : ℤ) + 1)) u = 0) :
    u ∈ traceFiltration R coeff n := by
  refine ⟨hu.1,fun i hi => ?_⟩
  by_cases h : i = -((n : ℤ) + 1)
  · exact h ▸ hz
  exact hu.2 i (by omega)

theorem trace_simple_filtration {H : Type*} [Group H] [Finite H]
    [MulSemiringAction H U] [SMulCommClass H L U] [FaithfulSMul H U]
    (R : Submodule L U) (coeff : ℤ → U →ₗ[L] L)
    (invariant : ∀ u ∈ R, ∀ h : H, h • u = u)
    (degree : ∀ u ∈ R, (∀ i : ℤ, i < -1 → coeff i u = 0) →
      (¬ ∃ b : L, u = algebraMap L U b) →
      0 < finrank (adjoin L ({u} : Set U)) U ∧
      finrank (adjoin L ({u} : Set U)) U ≤ Nat.card H)
    (genus : ∀ u : U, adjoin L ({u} : Set U) ≠
      FixedPoints.intermediateField (F := L) (E := U) H) :
    ∀ u ∈ traceFiltration R coeff 1, ∃ b : L, u = algebraMap L U b :=
  trace_simple _ (fun u h => invariant u h.1) (fun u h => degree u h.1 h.2) genus

end Q484.Crystal
