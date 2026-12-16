import Q473Plus.Elliptic.Conclusion
import Q473Plus.ActualCoordinates
import Q473Plus.AllPrimes

namespace Q473Plus.Elliptic.Theta
open Filter Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge

theorem memberTwo {d : ℕ} (analytic : GeometricUniformisation) (i : Member 1 d)
    [∀ h, Finite (torsionOver i.variety (solvableLayer i.K h))]
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0) :
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) := by
  apply totalTwo i.variety S hp support
  intro p h
  letI : Fact p.Prime := ⟨hp p h⟩
  letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
  exact (elliptic (p := p) i.variety (actualCoordinates analytic p i)).2

end Q473Plus.Elliptic.Theta
