import Q484.Spectral.SweepAggregate
import Q484.Spectral.SweepCells

namespace Q484.Spectral
open Real Filter Topology Finset
open scoped Classical
noncomputable section

abbrev GridProfile (r R : ℕ) (l u : ℝ) :=
  ↥(sweepProfiles (Fin r → Fin R) (Fin (R^3)) l u)

def gridCorrection (r R : ℕ) (l u : ℝ) (p : GridProfile r R l u) :=
  (∑ c, sweepFraction p.val c) / Fintype.card (Fin r → Fin R)

def gridAllowance (r R : ℕ) (M A L l u C δ : ℝ) (p : GridProfile r R l u) :=
  (R : ℝ)^(r+2) * (M + (l+u)*A + L*patternEntropy (gridCorrection r R l u p) + C*δ)

private theorem gridWords {C I : Type} [Fintype I] (w : C → I → Fin 3) (c : C) :
    w c ∈ sweepLocalWords I (sweepMultiplicity w c) ∧
    ∀ x ∈ sweepLocalWords I (sweepMultiplicity w c), ∀ j : Fin 3,
      (univ.filter fun i => x i = j).card = sweepMultiplicity w c j :=
  ⟨mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩, fun _ hx => (mem_filter.mp hx).2⟩

theorem gridValid (r R : ℕ) (l u : ℝ) (hR : 0 < R) (p : GridProfile r R l u) :
    gridCorrection r R l u p ∈ Set.Icc (0:ℝ) 1 ∧ gridCorrection r R l u p ≤ l+u := by
  letI : NeZero R := ⟨hR.ne'⟩
  obtain ⟨p,hp⟩ := p
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  have hs := (mem_filter.mp hw).2
  have h := sweepProfileBound w (fun c => sweepLocalWords (Fin (R^3)) (sweepMultiplicity w c))
    (fun _ => 0) l u 1 0 0 0 hs.1 hs.2 (fun c => (gridWords w c).1)
    (fun c => (gridWords w c).2) zero_lt_one le_rfl le_rfl le_rfl (by simp)
  exact ⟨h.1, h.2.1⟩

def sweepOfGrid (r : ℕ) (w M A L l u C δ T : ℝ) (ht : 0 ≤ T)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (flux cost loss : ℕ → ℝ)
    (small : Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0))
    (mesh : ∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * w ≤ flux R + (R : ℝ)^(r+2) * (C*δ))
    (boundary : ∀ᶠ (R : ℕ) in atTop, flux R ≤ cost R + loss R)
    (total : ∀ᶠ (R : ℕ) in atTop, ∀ x : ℝ, (∀ p, gridAllowance r R M A L l u C δ p ≤ x) →
      cost R ≤ x + T * (log (Fintype.card (GridProfile r R l u)) / log 2)) :
    SweepEstimates w M A L l u C δ := by
  letI : ∀ R, Nonempty (GridProfile r R l u) := fun R =>
    by obtain ⟨p,hp⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu; exact ⟨⟨p,hp⟩⟩
  refine sweepOfPatterns r w M A L l u C δ T ht (fun R => GridProfile r R l u)
    (fun R => gridCorrection r R l u) (fun R => gridAllowance r R M A L l u C δ)
    flux cost loss small mesh boundary ?_ ?_ (Eventually.of_forall fun _ _ => le_rfl) total
  · refine Eventually.of_forall fun R => ?_
    unfold GridProfile
    rw [Fintype.card_coe]
    exact sweepProfileCount _ R r (by simp) (by simp)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    exact gridValid r R l u hR

end
end Q484.Spectral


