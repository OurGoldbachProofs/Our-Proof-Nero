import Mathlib

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def inverseChart (eqs : Set (MvPolynomial ι k)) (f : MvPolynomial ι k) :
    Set (MvPolynomial (Option ι) k) :=
  insert (rename some f * X none - 1) (rename some '' eqs)

theorem inverse_chart_spec (eqs : Set (MvPolynomial ι k)) (f : MvPolynomial ι k)
    (z : Option ι → Ω) :
    (∀ p ∈ inverseChart eqs f, aeval z p = 0) ↔
    (∀ p ∈ eqs, aeval (z ∘ some) p = 0) ∧ aeval (z ∘ some) f * z none = 1 := by
  have ev (p : MvPolynomial ι k) : aeval z (rename some p) = aeval (z ∘ some) p := by
    have h : (aeval (R := k) z).comp (rename some) = aeval (z ∘ some) := by ext; simp
    exact DFunLike.congr_fun h p
  simp only [inverseChart, Set.forall_mem_insert, Set.forall_mem_image, map_sub, map_mul,
    ev, aeval_X, map_one, sub_eq_zero, and_comm]

theorem exists_inverse_chart (eqs : Set (MvPolynomial ι k)) (f : MvPolynomial ι k)
    (x : ι → Ω) (hx : ∀ p ∈ eqs, aeval x p = 0) (hf : aeval x f ≠ 0) :
    ∃! z : Option ι → Ω, z ∘ some = x ∧ ∀ p ∈ inverseChart eqs f, aeval z p = 0 := by
  let z : Option ι → Ω := fun i => Option.elim i (aeval x f)⁻¹ x
  have hz : z ∘ some = x := rfl
  refine ⟨z, ⟨hz, (inverse_chart_spec eqs f z).mpr ?_⟩, ?_⟩
  · rw [hz]
    exact ⟨hx, mul_inv_cancel₀ hf⟩
  · rintro y ⟨hy,he⟩
    have hu := ((inverse_chart_spec eqs f y).mp he).2
    rw [hy] at hu
    funext i
    cases i with
    | some i => exact congrFun hy i
    | none => exact mul_left_cancel₀ hf (hu.trans (mul_inv_cancel₀ hf).symm)

end Q473Plus.Effect.Atlas

