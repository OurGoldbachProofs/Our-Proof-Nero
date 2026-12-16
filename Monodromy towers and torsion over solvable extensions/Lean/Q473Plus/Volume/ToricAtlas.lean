import Q473Plus.Volume.Toric
import Q473Plus.Volume.MarkedSheets

namespace Q473Plus.Volume.Cartier

variable {A M I ι : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)]
    [FiniteDimensional ℂ A] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

/-- A local loop together with the lattice describing a connected
branch of the cover. A short ray has an index in the fixed extraction. -/
structure BranchData (r : Ray) (ε : ℚ) (ι : Type) where
  rank : ℕ
  L : AddSubgroup (Fin rank → ℤ)
  v : Fin rank → ℤ
  s : ℕ
  label : ε * r.length < 1 → ι
  he : r.e = addOrderOf (v : (Fin rank → ℤ) ⧸ L)
  hf : r.finiteRay ↔ s ≠ 0
  ho : r.finiteRay → r.order = s

def BranchData.selected {r : Ray} {ε : ℚ} (D : BranchData r ε ι) : Prop :=
  MarkedIndex D.s ((ε * r.length : ℚ) : ℝ)
    (Function.minimalPeriod (Equiv.addLeft (D.v : (Fin D.rank → ℤ) ⧸ D.L)) 0)

open scoped Classical

/-- On the clopen selected part use the full pullback of the extracted
equation, and on its complement the unit ideal. The choice of frame is
immaterial. -/
noncomputable def restrictionsFromToricCharts [Finite I] {J : Type} {S : J → Type}
    [∀ j, CommRing (S j)] [∀ j, Algebra ℂ (S j)] [∀ j, IsDomain (S j)]
    (m : ℕ) (chart : ∀ i, A →ₗ[ℂ] R i) (logChart : ∀ j, M →ₗ[ℂ] S j)
    (center : J → I) (pullRing : ∀ j, R (center j) →+* S j)
    (x : ι → ∀ i, R i) (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ v, BoundaryAtlas chart (x v) m) [∀ v, FiniteDimensional ℂ (B v).sections]
    (ray : J → Ray) {ε : ℚ} (hε : 0 ≤ ε)
    (C : ∀ j, ToricPatch (ray j) m ε (S j))
    (D : ∀ j, BranchData (ray j) ε ι)
    (eqn : ∀ j h, Associated (pullRing j (x ((D j).label h) (center j)))
      (if (D j).selected then (C j).extracted else 1))
    (pull : A →ₗ[ℂ] M)
    (faithful : ∃ j, Function.Injective (chart (center j)) ∧
      Function.Injective (pullRing j) ∧ (C j).multiplier ≠ 0)
    (transition : ∀ j s, logChart j (pull s) =
      (C j).multiplier * pullRing j (chart (center j) s)) :
    Restrictions ι m := by
  refine restrictionsFromAtlas m chart logChart center pullRing x hx B
    (fun j => (C j).z (C j).a) (fun j => (C j).multiplier) ray hε
    (fun j => (C j).chart) ?_ pull faithful transition
  intro j hj
  have H := ((ray j).marked_iff_sheet ε (D j).s (D j).L (D j).v 0
    (D j).he (D j).hf (D j).ho).mp hj
  have hs : (D j).selected := H.2
  have heq := eqn j H.1
  rw [if_pos hs] at heq
  exact ⟨(D j).label H.1, (C j).divides_extracted.trans heq.symm.dvd⟩

end Q473Plus.Volume.Cartier
