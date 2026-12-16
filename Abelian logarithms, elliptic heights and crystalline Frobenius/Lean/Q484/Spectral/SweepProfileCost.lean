import Q484.Spectral.SweepFactor
import Q484.Spectral.SweepProfileBound
import Q484.Spectral.SweepUniformSum

namespace Q484.Spectral
open Finset Real
open scoped Classical
noncomputable section

variable {C I : Type} [Fintype C] [Fintype I] [Nonempty C] [Nonempty I]

def sweepProfiles (C I : Type) [Fintype C] [Fintype I] (l u : ℝ) :=
  (sweepWords (C := C) (I := I) l u).image sweepMultiplicity

omit [Nonempty C] [Nonempty I] in
theorem sweepProfiles_nonempty {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    (sweepProfiles C I l u).Nonempty := by
  let w : C → I → Fin 3 := fun _ _ => 0
  apply Finset.Nonempty.image
  refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp [sweepMultiplicity, w]
  constructor <;> positivity

theorem sweepProfileCost {l u : ℝ} (p : ↥(sweepProfiles C I l u))
    (cell : C → ℝ) (R r : ℕ) (M A L : ℝ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (selector : ∀ c, cell c ≤ ((p.val c 0).val : ℝ) * M +
      ((p.val c 1).val + (p.val c 2).val : ℝ) * A +
        L * (log ((sweepLocalWords I (p.val c)).card : ℝ) / log 2)) :
    let v := (∑ c, sweepFraction p.val c) / Fintype.card C
    v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
    ∑ c, cell c / R ≤ (R : ℝ)^(r+2) * (M + (l+u)*A + L*patternEntropy v) := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨hl,hu⟩ := (mem_filter.mp hw).2
  have hc : ((Fintype.card C : ℝ) * Fintype.card I / R) = (R : ℝ)^(r+2) := by
    rw [hC,hI,Nat.cast_pow,Nat.cast_pow,pow_add]
    have hr : (R : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hc]
  refine sweepProfileBound w (fun c => sweepLocalWords I (sweepMultiplicity w c))
    cell l u R M A L hl hu (fun c => mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩) (fun _ _ hz => (mem_filter.mp hz).2) (by positivity) hM ha hL ?_
  · intro c
    have hz : Fintype.card I - correctionCount (w c) = (sweepMultiplicity w c 0).val := by
      change Fintype.card I - (univ.filter fun i => w c i ≠ 0).card =
        (univ.filter fun i => w c i = 0).card
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset I))
        (fun i => w c i = 0)
      rw [Finset.card_univ] at h
      change (univ.filter fun i => w c i = 0).card + (univ.filter fun i => w c i ≠ 0).card = Fintype.card I at h
      omega
    rw [hz, sweepProfileCorrections, Nat.cast_add]
    exact selector c
end
end Q484.Spectral



