import Q473Plus.Exact.CornerLog
import Q473Plus.Exact.StableProjection
import Q473Plus.Exact.TransposeOpen
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem log_presentation [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    ∃ (P : Module.End ℚ_[p] (N → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → N → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice (Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n))
          (Submodule.map (P.restrictScalars ℤ_[p]) Lat) := by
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
  obtain ⟨k,f,hgen⟩ := fixed_generators H (⋂ n, closedLevel H n)
  refine ⟨P,proj,k,f,comm,fixes,fixed,hgen,?_⟩
  filter_upwards [projected_tower H A comm proj fixes (transpose_open H A fixed W simple cover),
    corner_factor H P proj comm fixes] with n hn hu
  obtain ⟨u,unit,fac⟩ := hu
  rw [hn,hgen,differencesEqLogImage _ _ _ (fun i => cornerLog H P proj i.val) u unit fac,
    show Set.range (fun i : ↥(closedLevel H n) => cornerLog H P proj i.val) =
      cornerLog H P proj '' closedLevel H n from Set.image_eq_range _ _ |>.symm]
end Q473Plus.Exact
