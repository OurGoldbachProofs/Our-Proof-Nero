import Q473Plus.ActualCoreSpectrum
import Q473Plus.ActualLaws
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge
variable {g d : ℕ}
theorem primary_core (analytic : GeometricUniformisation) (i : Member g d)
    [∀ h, Finite (torsionOver i.variety (solvableLayer i.K h))]
    (p : ℕ) [Fact p.Prime] (faltings : TateSemisimplicity) (ref : FreeLieReferences p) :
    Finite (primaryPart (SolTorsion i.variety) p) ↔
      coreSpace (actualImage analytic p i) = ⊥ := by
  classical
  letI : ∀ h, Finite (PrimaryTower i.variety p h) := fun h => primaryFinite i.variety p h
  obtain ⟨a,r,b,q,hq,per,_,pos,card,law⟩ := actual_core_spectrum analytic i faltings ref
  rw [primary_finite_iff_zero i.variety (Fact.out : p.Prime) hq a b r pos per law,
    ← Submodule.finrank_eq_zero,← card,Fintype.card_eq_zero_iff]
  constructor
  · exact fun h => ⟨fun j => (lt_irrefl (0 : ℚ)) (by simpa [h] using j.property)⟩
  · intro h j
    exact le_antisymm (le_of_not_gt (fun hj => h.false ⟨j,hj⟩)) (pos j)
end Q473Plus
