import Q484.Spectral.SweepProfileCost
import Q484.Spectral.SweepCellSelector

namespace Q484.Spectral
open Real Finset
open scoped Classical
noncomputable section
variable {C I S : Type} [Fintype C] [Fintype I] [Fintype S]
    [Nonempty C] [Nonempty I] {l u : ℝ}

def sweepCellValue (p : ↥(sweepProfiles C I l u)) (P : C → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : C → I → Fin 3 → (∀ i, D i) → ℂ)
    (a : C → ℝ) (c : C) :=
  a c * (log ((P c).value (fun s => I → D s)
    (∑ x ∈ sweepLocalWords I (p.val c), sweepCellTensor D (V c) x)) / log 2)

theorem sweepCells (p : ↥(sweepProfiles C I l u)) (P : C → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : C → I → Fin 3 → (∀ i, D i) → ℂ)
    (a : C → ℝ) (R r : ℕ) (M A L : ℝ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (scale : ∀ c, a c ∈ Set.Icc (0:ℝ) L)
    (single : ∀ c i j, V c i j ≠ 0 →
      a c * (log ((P c).value D (V c i j)) / log 2) ≤ if j = 0 then M else A) :
    let v := (∑ c, sweepFraction p.val c) / Fintype.card C
    v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
    ∑ c, sweepCellValue p P D V a c / R ≤
      (R : ℝ)^(r+2) * (M + (l+u)*A + L*patternEntropy v) := by
  apply sweepProfileCost p (sweepCellValue p P D V a) R r M A L hC hI hR hM ha hL
  intro c
  let W := sweepLocalWords I (p.val c)
  have hw : W.Nonempty := by
    obtain ⟨w,_,he⟩ := mem_image.mp p.property
    refine ⟨w c, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
    rw [← he]
    rfl
  by_cases hn : ∑ x ∈ W, sweepCellTensor D (V c) x = 0
  · unfold sweepCellValue
    unfold W at hn
    rw [hn, (P c).zero, Real.log_zero, zero_div, mul_zero]
    have hc : 1 ≤ ((sweepLocalWords I (p.val c)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hw
    have hlog := Real.log_nonneg hc
    have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  · exact sweepCellSelector (P c) D (V c) W (p.val c) (a c) L M A
      (scale c).1 (scale c).2 (fun _ hx => (mem_filter.mp hx).2) (single c) hn

end
end Q484.Spectral


