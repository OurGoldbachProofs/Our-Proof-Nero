import Q473Plus.Exact.CoordinateDepthAny
import Q473Plus.Exact.AtomCoordinates
import Q473Plus.Exact.Primitive
import Q473Plus.Exact.Normalized
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A

set_option maxHeartbeats 800000 in
theorem atom_states (L : ℕ → Submodule ℤ_[p] V)
    (compact : ∀ n, IsCompact (L n : Set V))
    (shrink : ∀ U ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ U)
    (span : ∀ n, Submodule.span ℚ_[p] (L n : Set V) = ⊤)
    (Q : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (Q : Set V) = ⊤)
    (stable : ∀ x ∈ Q, ∀ n y, y ∈ L n → E ⁅E.symm x,E.symm y⁆ ∈ L n)
    (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (sp : ∀ x ∈ Q, ∀ y ∈ P, E ⁅E.symm x,E.symm y⁆ ∈ P)
    (e : (R → ℤ_[p]) ≃L[ℤ_[p]] P) (hc : IsCompact (P : Set V))
    (box : ∀ x, (∀ i j, ‖atomCoord E b i j x‖ ≤ 1) → x ∈ P) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V),
      Finite (Set.range F) ∧
      (∀ n, L n = (F n).map (transportScale E fun i => (p : ℚ_[p]) ^ d n i)) ∧
      (∀ n x, x ∈ F n → ∀ i j, ‖atomCoord E b i j x‖ ≤ 1) ∧
      (∀ n i, ∃ x ∈ F n, ∃ j, ‖atomCoord E b i j x‖ = 1) ∧
      ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ) := by
  let coord := fun i j x => atomCoord E b i j x
  have cont : ∀ i j, Continuous (coord i j) := fun i j =>
    (atomCoord E b i j).continuous_of_finiteDimensional
  obtain ⟨d,upper,hit,diverge⟩ := coordinateDepthAny (fun n => (L n : Set V)) compact shrink
    coord cont (fun i j => map_zero _) (fun n => coord_active E b _ (span n))
  let a := fun n i => ((p : ℚ_[p]) ^ d n i)⁻¹
  let F := fun n => (L n).map (transportScale E (a n))
  have prop := fun n => scaleBack (transportScale E) (scale_one E) (scale_mul E)
    coord (coord_diag E b) (L n) (d n) (upper n) (hit n)
  have sub (n : ℕ) : F n ≤ P := fun x hx => box x ((prop n).2.1 x hx)
  have stab : ∀ x ∈ Q, ∀ n y, y ∈ F n → E ⁅E.symm x,E.symm y⁆ ∈ F n :=
    fun x hx n => scale_stable E Q (L n) (fun z hz => stable z hz n) (a n) x hx
  obtain ⟨W,hw,lo⟩ := ideal_inner E F Q full stab P op sp e (finrank_eq_card_basis b)
    hc coord cont (coord_detect E b)
  exact ⟨d,F,compactStates F P hc sub W hw (fun n => lo n (sub n) (prop n).2.2),
    fun n => (prop n).1,fun n => (prop n).2.1,fun n => (prop n).2.2,diverge⟩
end Q473Plus.Exact
