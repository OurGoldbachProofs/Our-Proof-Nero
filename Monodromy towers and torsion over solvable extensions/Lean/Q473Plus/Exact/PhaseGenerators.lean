import Q473Plus.Exact.PhaseExpansion
import Q473Plus.Exact.ProjectedGenerators
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
variable (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    [LieAlgebra.IsSemisimple ℚ_[p] T]
local notation "Idx" => SimpleIndex ℚ_[p] T
variable [Fintype (SimpleIndex ℚ_[p] T)]
variable {B K J : Type} (f : K → N → ℚ_[p]) (w : B → J → T)
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
noncomputable def phaseVectors (s : B) : K ⊕ (J × N) → Option Idx → N → ℚ_[p] :=
  Sum.elim (fun k i => i.elim (f k) (fun _ => 0)) (fun j i =>
    phaseBlock P T i (w s j.1) (P (integralInclusion (Pi.single j.2 1))))

theorem phase_generators (proj : ∀ x, P (P x) = P x) (u : ℕ → B) (d : ℕ → Idx → ℤ)
    (gen : ∀ᶠ n in atTop, Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range fun j =>
          (extendOperator P (atomScale (fun i => (p : ℚ_[p]) ^ d n i) (w (u n) j)).val).restrictScalars ℤ_[p]))
    (coin : ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice ((cornerIntegral H P n).map (cornerExtension P proj))
          (Submodule.map (P.restrictScalars ℤ_[p]) Lat)) :
    ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ i : Option Idx,
        (p : ℚ_[p]) ^ (i.elim 0 (d n)) • phaseVectors P T f w (u n) j i) := by
  filter_upwards [gen,coin] with n hn hc
  let F := fun j => (extendOperator P (atomScale (fun i => (p : ℚ_[p]) ^ d n i)
    (w (u n) j)).val).restrictScalars ℤ_[p]
  let v := fun j : N => P (integralInclusion (Pi.single j 1))
  have a := actionGeneratorSpan F v LinearMap.id
  rw [Submodule.map_id] at a
  rw [hc,corner_image,hn,projected_basis]
  change Submodule.span ℤ_[p] (Set.range f) ⊔ actionLattice (Submodule.span ℤ_[p] (Set.range F))
    (Submodule.span ℤ_[p] (Set.range v)) = _
  rw [a,← Submodule.span_union,← Set.Sum.elim_range]
  apply congrArg (Submodule.span ℤ_[p])
  apply congrArg Set.range
  funext j
  rcases j with k | ⟨j,l⟩
  · simp [phaseVectors,Fintype.sum_option]
  · exact phase_expansion P T (d n) (w (u n) j) (v l)
end Q473Plus.Exact
