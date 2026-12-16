import Q473Plus.Cad.Preserve
import Q473Plus.Cad.TangentSpace
import Q473Plus.Cad.Core
import Q473Plus.Cad.Rational

namespace Q473Plus.Cad

variable {k A G L : Type*} [NontriviallyNormedField k] [Algebra ℚ k]
  [NormedRing A] [NormedAlgebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra.IsSemisimple ℚ L]

theorem rational_kernel_exists (ρ : G →* Aˣ) (H : Subgroup G)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (hspan : Submodule.span k (Set.range f) = curveSpace k ρ ⊤)
    (hproper : ¬ curveSpace k ρ ⊤ ≤ curveSpace k ρ H) :
    ∃ D : LieIdeal ℚ L, (∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H) ∧ retainedSum D ≠ ⊥ := by
  have hi := tangentCore_ideal ρ H (curveSpace k ρ H) (fun _ => Iff.rfl)
  have ht (x : L) : f x ∈ curveSpace k ρ ⊤ := by
    rw [← hspan]
    exact Submodule.subset_span ⟨x, rfl⟩
  let D := rationalPart f (tangentCore k ρ H) hbr (fun x Y hy => hi.2 _ _ (ht x) hy)
  refine ⟨D, fun _ => Iff.rfl, retained_ne_bot D ?_⟩
  intro he
  apply hproper
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ D := by rw [he]; exact LieSubmodule.mem_top _
  exact hi.1 _ hx

def factorPermutation (D : LieIdeal ℚ L) (g : L ≃ₗ⁅ℚ⁆ L)
    (h : ∀ x, g x ∈ D ↔ x ∈ D) : Equiv.Perm (retainedSum D) where
  toFun x := ⟨g x.val, preserves_retained D g (fun y hy =>
    (h _).1 (by simpa using hy)) _ x.property⟩
  invFun x := ⟨g.symm x.val, preserves_retained D g.symm (fun y hy =>
    (h y).2 hy) _ x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)

end Q473Plus.Cad
