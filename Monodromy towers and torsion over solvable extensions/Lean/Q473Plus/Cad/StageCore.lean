import Q473Plus.Cad.CanonicalCore
import Q473Plus.Cad.StableLevel
import Q473Plus.Cad.OpenRestriction
open Set Filter LieAlgebra
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

theorem stage_span (ρ : G →* Aˣ) (U : Subgroup G) (hu : IsOpen (U : Set G))
    (f : L →ₗ[ℚ] A)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤) :
    Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] (ρ.comp U.subtype) ⊤ := by
  rw [span]
  ext x
  change groupTangent ℚ_[p] ρ ⊤ x ↔ groupTangent ℚ_[p] (ρ.comp U.subtype) ⊤ x
  simpa using (restrict_tangent (k := ℚ_[p]) ρ U hu ⊤ x).symm

theorem stage_core (ρ : G →* Aˣ) (hc : Continuous (fun g => (ρ g : A)))
    (H : Subgroup G) (T : ℕ → Subgroup G) (op : ∀ j, IsOpen (T j : Set G))
    (anti : Antitone T) (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤) :
    ∀ᶠ j in atTop,
      rationalCore p (ρ.comp (T j).subtype) (H.comap (T j).subtype) f hbr
        (stage_span ρ (T j) (op j) f span) = rationalCore p ρ H f hbr span ∧
      ∀ g : T j, ∀ Y ∈ tangentCore ℚ_[p] (ρ.comp (T j).subtype) (H.comap (T j).subtype),
        adjointMatrix (ρ.comp (T j).subtype) g Y ∈
          tangentCore ℚ_[p] (ρ.comp (T j).subtype) (H.comap (T j).subtype) := by
  obtain ⟨b,h⟩ := stable_level ρ hc H u br (by rw [range]; exact fun _ => Iff.rfl)
    (fun i => (T i : Set G)) (fun i => (T i).isClosed_of_isOpen (op i))
    (fun _ _ h => anti h) eq
  filter_upwards [eventually_ge_atTop b] with j hj
  constructor
  · ext x
    rw [rationalCore_mem,rationalCore_mem,restrict_core _ ρ (T j) (op j)]
  · rw [restrict_core _ ρ (T j) (op j)]
    exact fun g => h j hj g g.property
end Q473Plus.Cad
