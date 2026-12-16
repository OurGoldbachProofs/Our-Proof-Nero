import Q473Plus.Volume.MarkedCoefficient
import Q473Plus.Volume.CartierCover

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (chart : ∀ j, A →ₗ[ℂ] Γ(Z, W j)) (generic : A →ₗ[ℂ] Z.functionField)
    (matching : ∀ t j, genericSection Z W w j (hZ j) (chart j t) = generic t)

include matching in
theorem marked_membership_iff (t : A) :
    generic t ∈ markedCoefficientSpace Z W hZ w m equations ↔
      t ∈ ⨅ i, globalVanishing chart (equations i) m := by
  constructor
  · intro ht
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply (Submodule.mem_iInf (fun j => vanishing (chart j) (equations i j) m)).mpr
    intro j
    exact marked_coefficient_dvd Z W hZ w m equations ⟨generic t, ht⟩ j
      (chart j t) (matching t j) i
  · intro ht
    unfold markedCoefficientSpace
    apply (Submodule.mem_iInf _).mpr
    intro j
    refine ⟨chart j t, ?_, matching t j⟩
    change chart j t ∈ (⨅ i, Ideal.span {equations i j ^ m} : Ideal Γ(Z, W j))
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply Ideal.mem_span_singleton.mpr
    have hi := (Submodule.mem_iInf _).mp ht i
    exact (Submodule.mem_iInf (fun k => vanishing (chart k) (equations i k) m)).mp hi j

include matching in
theorem marked_filtered_injection {P : Type} [AddCommGroup P] [Module ℂ P]
    (hg : Function.Injective generic)
    (extension : ↥(markedCoefficientSpace Z W hZ w m equations) →ₗ[ℂ] P)
    (he : Function.Injective extension) :
    ∃ f : ↥(⨅ i, globalVanishing chart (equations i) m) →ₗ[ℂ] P, Function.Injective f := by
  let F := ⨅ i, globalVanishing chart (equations i) m
  let g := (generic.comp F.subtype).codRestrict (markedCoefficientSpace Z W hZ w m equations)
    (fun t => (marked_membership_iff Z W hZ w m equations chart generic matching t.val).mpr t.property)
  refine ⟨extension.comp g, he.comp ?_⟩
  intro t u h
  exact Subtype.ext (hg (congrArg Subtype.val h))

end Q473Plus.Volume.Cartier
