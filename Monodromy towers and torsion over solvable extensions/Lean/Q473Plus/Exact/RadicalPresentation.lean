import Q473Plus.Exact.OperatorDynkin
import Q473Plus.Exact.CornerStable
import Q473Plus.Exact.CornerLog
import Q473Plus.Exact.StableProjection
import Q473Plus.Exact.TransposeOpen
open Set Module Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

open Filter NormedSpace Q473Plus.Cad
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem radical_presentation [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤)
    (formula : ∀ P : Module.End ℚ_[p] (N → ℚ_[p]),
      formalDynkin (operator_radius p (CornerEnd P)) (operatorBracket p (CornerEnd P))) :
    ∃ (P : Module.End ℚ_[p] (N → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → N → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      (∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T) ∧
      ∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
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
  obtain ⟨S,eq,closed,perfect,rad⟩ := corner_radical H P proj comm fixes W simple cover
    (operatorBracket p (CornerEnd P)) (fun _ _ => rfl) (formula P)
  refine ⟨P,proj,k,f,comm,fixes,fixed,hgen,S,closed,perfect,rad,?_⟩
  filter_upwards [projected_tower H A comm proj fixes (transpose_open H A fixed W simple cover),
    corner_factor H P proj comm fixes,eq] with n hn hu he
  refine ⟨he,?_⟩
  obtain ⟨u,unit,fac⟩ := hu
  rw [hn,hgen,differencesEqLogImage _ _ _ (fun i => cornerLog H P proj i.val) u unit fac,
    show Set.range (fun i : ↥(closedLevel H n) => cornerLog H P proj i.val) =
      cornerLog H P proj '' closedLevel H n from Set.image_eq_range _ _ |>.symm]
end Q473Plus.Exact
