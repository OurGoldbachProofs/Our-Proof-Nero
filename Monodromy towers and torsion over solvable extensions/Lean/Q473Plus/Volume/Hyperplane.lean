import Q473Plus.Volume.TwistCost

open Filter Module
namespace Q473Plus.Volume

structure MemberRestriction (A B : Type) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] where
  W : Type
  [wAdd : AddCommGroup W]
  [wModule : Module ℂ W]
  [wFinite : FiniteDimensional ℂ W]
  Ample : Type
  [hAdd : AddCommGroup Ample]
  [hModule : Module ℂ Ample]
  [hFinite : FiniteDimensional ℂ Ample]
  multiply : A →ₗ[ℂ] B
  restrict : B →ₗ[ℂ] W
  compare : W →ₗ[ℂ] Ample
  regular : Function.Injective multiply
  exactness : LinearMap.ker restrict ≤ LinearMap.range multiply
  avoid : Function.Injective compare

namespace MemberRestriction
attribute [instance] wAdd wModule wFinite hAdd hModule hFinite

theorem asymptotic {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)] [∀ k, FiniteDimensional ℂ (B k)]
    (H : ∀ k, MemberRestriction (A k) (B k))
    (p : Polynomial ℝ) (m : ℕ → ℝ)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (H k).Ample : ℝ) = p.eval (m k)) :
    ∀ᶠ k in atTop, (finrank ℂ (A k) : ℝ) ≤ finrank ℂ (B k) ∧
      (finrank ℂ (B k) : ℝ) ≤ finrank ℂ (A k) + p.eval (m k) := by
  filter_upwards [hilbert] with k hk
  have h := fixed_member_rank (H k).multiply (H k).restrict (H k).regular (H k).exactness
  have h' := h.2.trans (Nat.add_le_add_left
    (LinearMap.finrank_le_finrank_of_injective (H k).avoid) _)
  rw [← hk]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h'⟩

end MemberRestriction
end Q473Plus.Volume
