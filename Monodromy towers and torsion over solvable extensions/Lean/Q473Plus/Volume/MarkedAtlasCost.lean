import Q473Plus.Volume.MarkedCost
import Q473Plus.Volume.Atlas
import Q473Plus.Volume.MarkedFiltration
import Q473Plus.Volume.ChartAssembly

open AlgebraicGeometry Module

namespace Q473Plus.Volume.Cartier

theorem marked_atlas_cost (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
    [Algebra ℂ Z.functionField] {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ) (m : ℕ) (x : ι → ∀ j, Γ(Z, W j))
    {A P : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (chart : ∀ j, A →ₗ[ℂ] Γ(Z, W j)) (generic : A →ₗ[ℂ] Z.functionField)
    (matching : ∀ t j, genericSection Z W w j (hZ j) (chart j t) = generic t)
    (hg : Function.Injective generic)
    (extension : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] P)
    (he : Function.Injective extension)
    (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ v, BoundaryAtlas chart (x v) m) [∀ v, FiniteDimensional ℂ (B v).sections] :
    finrank ℂ A ≤ finrank ℂ P + m * ∑ v, finrank ℂ (B v).sections := by
  choose aux haux using fun v j hj => (B v).choose_section j hj
  refine marked_section_cost Z W hZ w m x chart generic matching hg extension he hx
    (fun v => (B v).sections)
    (fun v j hj i => Ideal.Quotient.mk (Ideal.span ({x v i} : Set _))
      ((B v).localValue j i (aux v j hj))) haux ?_
  intro v j hj s
  let L := B v
  exact restriction_matches (x v) L.left L.right L.f L.g (fun o => L.π o (L.ample o))
    chart (hx v) L.F L.G L.π L.hf L.hg L.u L.l L.ample (fun _ => rfl)
    L.hne L.heq L.hchart j (fun i => L.localValue j i (aux v j hj))
      (L.hb j hj (aux v j hj)) s

end Q473Plus.Volume.Cartier
