import Q473Plus.Exact.StableProjection
import Q473Plus.Exact.TransposeOpen
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem residual_split [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    ∃ P : Module.End ℤ_[p] (N → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
        differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
        differencesOn (rationalTranspose H) (Submodule.map P Lat) (closedLevel H n) := by
  obtain ⟨P,hc,hf,hr⟩ := stable_projection (transposeDual H) W cover simple (residualGroup H)
  let A := P.restrictScalars ℤ_[p]
  have comm (g : H) (x) : A (rationalTranspose H g x) = rationalTranspose H g (A x) := by
    have h := hc g⁻¹ x
    change A (rationalTranspose H (g⁻¹)⁻¹ x) = rationalTranspose H (g⁻¹)⁻¹ (A x) at h
    rwa [inv_inv] at h
  have proj (x) : A (A x) = A x := hr _ (fun g hg => hf g hg x)
  have fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (A x) = A x := by
    rw [← residual_set]
    intro g hg x
    have h := hf g⁻¹ ((residualGroup H).inv_mem hg) x
    change rationalTranspose H (g⁻¹)⁻¹ (A x) = A x at h
    rwa [inv_inv] at h
  have fixed : ∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → A x = x := by
    rw [← residual_set]
    exact fun x hx => hr x (fun g hg => hx _ ((residualGroup H).inv_mem hg))
  exact ⟨A,comm,proj,fixes,fixed,projected_tower H A comm proj fixes
    (transpose_open H A fixed W simple cover)⟩
end Q473Plus.Exact
