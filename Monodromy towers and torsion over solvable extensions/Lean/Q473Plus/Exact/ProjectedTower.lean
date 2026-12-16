import Q473Plus.Exact.RationalTranspose
open Set Module Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

noncomputable def closedLevel (n : ℕ) : Set H := closure (Subgroup.derivedSeries H n : Set H)

theorem closedLevel_anti : Antitone (closedLevel H) := by
  intro i j hij
  exact closure_mono (show (Subgroup.derivedSeries H j : Set H) ⊆
    (Subgroup.derivedSeries H i : Set H) from Subgroup.derivedSeries_antitone H hij)

local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem projected_tower [CompactSpace H]
    (P : Module.End ℤ_[p] (N → ℚ_[p]))
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (proj : ∀ x, P (P x) = P x)
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (full : IsOpen ((differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
      LinearMap.range P : Submodule ℤ_[p] (N → ℚ_[p])) : Set (N → ℚ_[p]))) :
    ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
      differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
      differencesOn (rationalTranspose H) (Submodule.map P Lat) (closedLevel H n) := by
  have c : Continuous (integralInclusion (p := p) (ι := N)) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have compact : IsCompact (Lat : Set (N → ℚ_[p])) := isCompact_range c
  filter_upwards [eventualSplit (rationalTranspose H) Lat compact (transpose_continuous H)
    (closedLevel H) (closedLevel_anti H) (fun _ => isClosed_closure) P comm proj fixes full] with n h
  exact (transpose_difference H n).trans h
end Q473Plus.Exact
