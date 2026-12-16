import Q473Plus.Exact.FixedGenerators
import Q473Plus.Exact.ProjectedGenerators
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem split_presentation [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    ∃ (P : Module.End ℤ_[p] (N → ℚ_[p])) (k : ℕ) (f : Fin k → N → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∀ (J : Type) (F : ℕ → J → Module.End ℤ_[p] (N → ℚ_[p])),
        (∀ᶠ n in atTop, ∃ log u : ↥(closedLevel H n) → Module.End ℤ_[p] (N → ℚ_[p]),
          (∀ i, (Submodule.map P Lat).map (u i) = Submodule.map P Lat) ∧
          (∀ i x, x ∈ Submodule.map P Lat →
            log i x = rationalTranspose H i.val (u i x) - u i x) ∧
          Submodule.span ℤ_[p] (Set.range log) = Submodule.span ℤ_[p] (Set.range (F n))) →
        ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
          Submodule.span ℤ_[p] (Set.range (Sum.elim f (fun j : J × N =>
            F n j.1 (P (integralInclusion (Pi.single j.2 1)))))) := by
  obtain ⟨P,comm,proj,fixes,fixed,_⟩ := residual_split H W simple cover
  obtain ⟨k,f,hf⟩ := fixed_generators H (⋂ n, closedLevel H n)
  refine ⟨P,k,f,comm,proj,fixes,fixed,hf,?_⟩
  exact fun _ F logs => projected_generators H P comm proj fixes
    (transpose_open H P fixed W simple cover) f hf F logs
end Q473Plus.Exact
