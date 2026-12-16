import Q473Plus.Exact.SaturatedReduction
import Q473Plus.Exact.ResidualSolvable
namespace Q473Plus.Exact
open Matrix Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
variable (W : Submodule ℚ_[p] (N → ℚ_[p])) (hw : stableUnder (rationalAction H) ⊤ W)
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
set_option maxHeartbeats 800000

noncomputable def constituentLattice : Submodule ℤ_[p] W :=
  (Lat).comap (W.subtype.restrictScalars ℤ_[p])

theorem constituent_open : IsOpen (constituentLattice W : Set W) :=
  (open_of_span Lat integral_full).preimage continuous_subtype_val

theorem constituent_compact : IsCompact (constituentLattice W : Set W) := by
  have c : Continuous (integralInclusion (p := p) (ι := N)) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have compact : IsCompact (Lat : Set (N → ℚ_[p])) := isCompact_range c
  exact W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage compact

noncomputable def constituentAction (stable : stableUnder (rationalAction H) ⊤ W) :
    H →* Module.End ℚ_[p] W where
  toFun g := ((rationalAction H g).comp W.subtype).codRestrict W
    (fun x => stable g trivial ⟨x.val,x.property,rfl⟩)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rationalAction H 1 x.val = x.val
    rw [map_one];rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rationalAction H (g*h) x.val = rationalAction H g (rationalAction H h x.val)
    rw [map_mul];rfl
include hw in
theorem constituent_stable (g : H) (x : W) (hx : x ∈ constituentLattice W) :
    constituentAction H W hw g x ∈ constituentLattice W := by
  obtain ⟨y,hy⟩ := hx
  change integralInclusion y = x.val at hy
  change rationalAction H g x.val ∈ Lat
  exact ⟨g.val.val *ᵥ y,by rw [integral_action,hy]⟩

include hw in
theorem constituent_continuous :
    Continuous fun z : H × W => constituentAction H W hw z.1 z.2 := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous fun z : H × W => ∑ j : N,
    ((z.1.val.val i j : ℤ_[p]) : ℚ_[p]) * z.2.val j
  apply continuous_finsetSum
  intro j _
  have c : Continuous (fun z : H × W => z.1.val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_subtype_val.comp (c.matrix_elem i j)).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
end Q473Plus.Exact
