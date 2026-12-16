import Q484.Spectral.StepIncidence
import Q484.Spectral.StationEmbedding
import Q484.Spectral.StationScale

namespace Q484.Spectral
variable {s : ℕ} {U : ℝ}

theorem previousStepPosition (j : Fin s) (U : ℝ) (b : Bool) :
    extendedPosition s U (previousSite s b j.succ) =
      if b then (stationAbscissa s U j.rev.val, 0)
      else stationPoint (U^20)⁻¹ (stationAbscissa s U j.rev.val) := by
  unfold previousSite
  split
  · rename_i h
    have eq : (⟨j.succ.val,h⟩ : Fin s).rev.val + 1 = j.rev.val := by
      change j.val + 1 < s at h
      change s - (j.val + 1 + 1) + 1 = s - (j.val + 1)
      omega
    cases b <;> rw [← eq] <;> rfl
  · rename_i h
    have eq : j.rev.val = 0 := by
      simp only [Fin.val_rev, Fin.val_succ] at *
      omega
    rw [eq]
    cases b <;> simp [extendedPosition, chainPosition, stationAbscissa, stationPoint]

theorem stepSite_range (j : Fin s) (U : ℝ) :
    let x := stationAbscissa s U
    let η := (U^20)⁻¹
    Set.range (extendedPosition s U ∘ stepSite j) =
      {(x j.rev.val, 0), stationPoint η (x j.rev.val),
       stationPoint η (x (j.rev.val + 1)), (x (j.rev.val + 1), 0)} := by
  intro x η
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨b,c⟩,rfl⟩
    cases b <;> cases c
    · exact Or.inl (previousStepPosition j U true)
    · exact Or.inr (Or.inl (previousStepPosition j U false))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(false,false), previousStepPosition j U true⟩
    · exact ⟨(false,true), previousStepPosition j U false⟩
    · exact ⟨(true,false), rfl⟩
    · exact ⟨(true,true), rfl⟩

theorem stepSiteScale (j : Fin s) (Δ : Set (ℝ × ℝ) → ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v})
    (tree : ∀ p q r v, Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U) :
    0 < Δ (Set.range (extendedPosition s U ∘ stepSite j)) ∧
    Δ (Set.range (extendedPosition s U ∘ stepSite j)) ≤
      2 * stationLength (stationAbscissa s U) (U^20)⁻¹ s j.rev.val := by
  obtain ⟨zero, _, bounds, gap, mono⟩ := stationAbscissa_bounds
    (Nat.zero_lt_of_lt j.isLt) hu hsize
  have h0 : 0 ≤ stationAbscissa s U j.rev.val := by
    cases h : j.rev.val with
    | zero => exact zero.ge
    | succ i => exact (bounds i (by omega)).1
  rw [stepSite_range]
  exact stationScale (x := stationAbscissa s U) Δ lower tree hu j.rev.isLt h0
    (bounds _ j.rev.isLt).2.2 (gap _ j.rev.isLt)

theorem stepSiteImageScale (j : Fin s) (Δ : Set (ℝ × ℝ) → ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v})
    (tree : ∀ p q r v, Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U) :
    0 < Δ (extendedPosition s U '' Set.range (stepSite j)) ∧
    Δ (extendedPosition s U '' Set.range (stepSite j)) ≤
      2 * stationLength (stationAbscissa s U) (U^20)⁻¹ s j.rev.val := by
  rw [← Set.range_comp]
  exact stepSiteScale j Δ lower tree hu hsize

end Q484.Spectral
