import Q484.Spectral.FlatCost
import Q484.Spectral.PlaneTrivial

namespace Q484.Spectral.FlatCost
open Q484.Tensor Real
open scoped Classical
noncomputable section
variable {δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost (finiteHullExtension δ))

def plane : WholePlane (finiteHullExtension δ) where
  atSites S _ x hx ap := (F.existsNormal x hx ap).choose
  adjoin S T _ _ p q hp hq ap aq rel D _ u V hv := by
    letI := u
    have n := (F.existsNormal q hq aq).choose_spec
    have m := (F.existsNormal p hp ap).choose_spec
    have h := n.placed (Sum.inl : S → S ⊕ T) (fun i => D (.inl i)) V hv
    rw [OrdinarySystem.placed_inl, show (fun i : S => q (.inl i)) = p from funext rel] at h
    exact h.symm.trans (m.value _ V hv)

theorem atNormal {S : Type} [Fintype S] (x : S → ℝ × ℝ) (hx : Function.Injective x)
    (ap : 0 < finiteHullExtension δ (Set.range x)) :
    ProbeNormal F.cost x (F.plane.atSites S x hx ap) (finiteHullExtension δ (Set.range x)) :=
  (F.existsNormal x hx ap).choose_spec

end
end Q484.Spectral.FlatCost
