import Q473Plus.LocalDivision

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.PrimeBridge Exact
variable {g d : ℕ}

/-- Integral representations with a choice of compatible division coordinates. -/
def IntegralTypes (g d p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N)
    (coord : ∀ i : Member g d, LayerCoordinates p N i.variety.Points)
    (c : ℕ) (f : Member g d → Fin c),
    ∀ i j, f i = f j →
      ∃ (a : Matrix.GeneralLinearGroup N ℤ_[p])
        (e : (LayerCoordinates.representation (Gal i.K) (coord i)).range ≃*
          (LayerCoordinates.representation (Gal j.K) (coord j)).range),
        ∀ b, a * b.val = (e b).val * a

theorem rigidity_of_integral_types (ps : PrimeClaim g d)
    (cards : ∀ h, CardinalityClaim g d h)
    (images : ∀ p : ℕ, ∀ [hp : Fact p.Prime], IntegralTypes g d p) :
    FilteredFiniteness g d := by
  apply filteredFiniteness_of_local ps
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,hN,dN,coord,c,f,same⟩ := images p
  refine ⟨c,f,fun i j h => ?_⟩
  obtain ⟨a,e,he⟩ := same i j h
  have fin : ∀ (z : Member g d) h, Finite (torsionOver z.variety (solvableLayer z.K h)) := by
    intro z n
    obtain ⟨_,bound⟩ := cards n
    exact (bound z.K z.variety z.dimension z.degree z.nonCM).1
  have := fin i
  have := fin j
  apply localFromDivision i.variety j.variety p
  intro n hn
  exact ⟨((divisionToMatrix i.variety (coord i) n hn).trans
    (conjugateFiltration a e he n)).trans
      (divisionToMatrix j.variety (coord j) n hn).symm⟩

end Q473Plus
