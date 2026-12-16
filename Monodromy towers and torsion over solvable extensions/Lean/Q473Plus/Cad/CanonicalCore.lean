import Q473Plus.Cad.LoopDetection
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

noncomputable def rationalCore (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    [IsScalarTower ℚ ℚ_[p] A] (ρ : G →* Aˣ) (H : Subgroup G)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤) : LieIdeal ℚ L :=
  rationalPart f (tangentCore ℚ_[p] ρ H) hbr (fun x Y hy =>
    (tangentCore_ideal ρ H (curveSpace ℚ_[p] ρ H) (fun _ => Iff.rfl)).2 _ _
      (span.le (Submodule.subset_span (Set.mem_range_self (f := f) x))) hy)

theorem rationalCore_mem (ρ : G →* Aˣ) (H : Subgroup G)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤) (x : L) :
    x ∈ rationalCore p ρ H f hbr span ↔ f x ∈ tangentCore ℚ_[p] ρ H := Iff.rfl
end Q473Plus.Cad
