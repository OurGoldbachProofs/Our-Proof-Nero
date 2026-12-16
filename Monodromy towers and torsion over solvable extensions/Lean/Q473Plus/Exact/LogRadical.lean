import Q473Plus.Exact.LogSpan
import Q473Plus.Exact.Semisimple
import Q473Plus.Exact.InvariantLog

namespace Q473Plus.Exact
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p : ℕ} [Fact p.Prime] {A V G J : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A] [Algebra ℚ A]
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Group G]

theorem logRadical (E : A →ₐ[ℚ_[p]] Module.End ℚ_[p] V)
    (ρ : G →* A) (H : Subgroup G) [H.Normal] (X : H → A)
    (small : ∀ g, X g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g : H, exp (X g) = ρ g.val)
    (W : J → Submodule ℚ_[p] V) (dec : ⨆ j, W j = ⊤)
    (simple : ∀ j, simpleUnder (E.toMonoidHom.comp ρ) ⊤ (W j))
    (perfect : let L := Submodule.span ℚ_[p] (Set.range X);
      L ≤ Submodule.span ℚ_[p] {z | ∃ a ∈ L, ∃ b ∈ L, a*b-b*a = z}) :
    ∃ S : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] V),
      S.toSubmodule = Submodule.span ℚ_[p] (Set.range fun g => E (X g)) ∧
      LieAlgebra.HasTrivialRadical ℚ_[p] S := by
  let L := Submodule.span ℚ_[p] (Set.range X)
  let S : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] V) :=
    { L.map E.toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        refine ⟨a*b-b*a,logSpanBracket (ρ.comp H.subtype) X small lift a ha b hb,?_⟩
        change E (a*b-b*a) = E a * E b - E b * E a
        rw [map_sub,map_mul,map_mul] }
  have eq : S.toSubmodule = Submodule.span ℚ_[p] (Set.range fun g => E (X g)) := by
    change (Submodule.span ℚ_[p] (Set.range X)).map E.toLinearMap = _
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  refine ⟨S,eq,semisimpleRestriction (E.toMonoidHom.comp ρ) H W dec simple S ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let U := Submodule.span ℚ_[p] {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z}
    have h : Submodule.span ℚ_[p] {z | ∃ a ∈ L, ∃ b ∈ L, a*b-b*a = z} ≤
        U.comap E.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      change E (a*b-b*a) ∈ U
      rw [map_sub,map_mul,map_mul]
      exact Submodule.subset_span ⟨E a,⟨a,ha,rfl⟩,E b,⟨b,hb,rfl⟩,rfl⟩
    exact h (perfect hx)
  · intro T
    change invariantSet (S.toSubmodule : Set _) T ↔ _
    rw [eq]
    exact invariantLog E (E.toMonoidHom.comp ρ) H X small (fun g => congrArg E (lift g)) T

end Q473Plus.Exact
