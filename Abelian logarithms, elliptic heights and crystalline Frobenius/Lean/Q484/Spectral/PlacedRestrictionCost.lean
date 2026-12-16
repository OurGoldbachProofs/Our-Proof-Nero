import Q484.Spectral.LatticeCellCostProduct

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {X O S : Type} [Fintype X] [Fintype O] [DecidableEq O] [Fintype S]

theorem placedRestrictionCost (H : OrdinarySystem X) (sites : O → S → X)
    (d : S → Type) [∀ i, Fintype (d i)] (B : O → (∀ s, d s) → ℂ)
    (D : X → Type) [∀ x, Fintype (D x)] (V : (∀ x, D x) → ℂ)
    (a : ℝ) (cost : O → ℝ) (ha : 0 ≤ a) (hn : V ≠ 0)
    (restriction : H.value D V ≤ H.value (fun x => ∀ o, incidenceBasis (sites o) d x)
      (siteProduct (fun o => incidenceTensor (sites o) d (B o))))
    (single : ∀ o, B o ≠ 0 → a * (log (H.placed (sites o) d (B o)) / log 2) ≤ cost o) :
    a * (log (H.value D V) / log 2) ≤ ∑ o, cost o := by
  have hp := zero_lt_one.trans_le (ordinary_one_le _ hn (H.value D)
    (H.value (fun _ => Unit)) (H.mono _ _) H.unit)
  have hin : siteProduct (fun o => incidenceTensor (sites o) d (B o)) ≠ 0 := by
    intro hz
    rw [hz,H.zero] at restriction
    exact hp.not_ge restriction
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log hp restriction) (Real.log_nonneg (by norm_num))) ha).trans
      (placedCellCostProduct H sites d B a cost hin single)


theorem placedRestrictionCostWith (H : OrdinarySystem X) (sites : O → S → X)
    (d : S → Type) [∀ i, Fintype (d i)] (B : O → (∀ s, d s) → ℂ)
    (D : X → Type) [∀ x, Fintype (D x)] (V : (∀ x, D x) → ℂ)
    (a : ℝ) (cost : O → ℝ) (ha : 0 ≤ a) (hn : V ≠ 0)
    (F : ∀ x, Fintype (∀ o, incidenceBasis (sites o) d x))
    (restriction : H.value D V ≤ @OrdinarySystem.value X _ H
      (fun x => ∀ o, incidenceBasis (sites o) d x) F
      (siteProduct (fun o => incidenceTensor (sites o) d (B o))))
    (single : ∀ o, B o ≠ 0 → a * (log (H.placed (sites o) d (B o)) / log 2) ≤ cost o) :
    a * (log (H.value D V) / log 2) ≤ ∑ o, cost o := by
  revert F
  let F₀ := fun x => (inferInstance : Fintype (∀ o, incidenceBasis (sites o) d x))
  intro F restriction
  have he : F = F₀ :=
    Subsingleton.elim _ _
  subst F
  exact placedRestrictionCost H sites d B D V a cost ha hn restriction single

end
end Q484.Spectral

