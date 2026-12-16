import Q473Plus.Exact.ProjectedGenerators
open Set Module Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

inductive ProjectedFamily (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    {S I K J : Type} [Fintype I] (u : ℕ → S) (D : ℕ → I → ℤ)
    (v : S → K ⊕ (J × N) → I → N → ℚ_[p]) : Prop where
  | split [CompactSpace H]
    (P : Module.End ℤ_[p] (N → ℚ_[p]))
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (proj : ∀ x, P (P x) = P x)
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (full : IsOpen ((differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
      LinearMap.range P : Submodule ℤ_[p] (N → ℚ_[p])) : Set (N → ℚ_[p])))
    (fixed : K → N → ℚ_[p])
    (hf : differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
      Submodule.span ℤ_[p] (Set.range fixed))
    (F : ℕ → J → Module.End ℤ_[p] (N → ℚ_[p]))
    (logs : ∀ᶠ n in atTop, ∃ log u : ↥(closedLevel H n) → Module.End ℤ_[p] (N → ℚ_[p]),
      (∀ i, (Submodule.map P Lat).map (u i) = Submodule.map P Lat) ∧
      (∀ i x, x ∈ Submodule.map P Lat →
        log i x = rationalTranspose H i.val (u i x) - u i x) ∧
      Submodule.span ℤ_[p] (Set.range log) = Submodule.span ℤ_[p] (Set.range (F n)))
    (const : ∀ᶠ n in atTop, ∀ k, fixed k = ∑ i, (p : ℚ_[p]) ^ D n i • v (u n) (.inl k) i)
    (decomp : ∀ᶠ n in atTop, ∀ j l, F n j (P (integralInclusion (Pi.single l 1))) =
      ∑ i, (p : ℚ_[p]) ^ D n i • v (u n) (.inr (j,l)) i) : ProjectedFamily H u D v

theorem ProjectedFamily.generates {S I K J : Type} [Fintype I] {u : ℕ → S} {D : ℕ → I → ℤ}
    {v : S → K ⊕ (J × N) → I → N → ℚ_[p]} (h : ProjectedFamily H u D v) :
    ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ i, (p : ℚ_[p]) ^ D n i • v (u n) j i) := by
  cases h with
  | split P comm proj fixes full fixed hf F logs const decomp =>
    filter_upwards [projected_generators H P comm proj fixes full fixed hf F logs,const,decomp]
      with n h c d
    rw [h]
    apply congrArg (Submodule.span ℤ_[p])
    apply congrArg Set.range
    funext j
    rcases j with k | ⟨j,l⟩
    · exact c k
    · exact d j l
end Q473Plus.Exact
