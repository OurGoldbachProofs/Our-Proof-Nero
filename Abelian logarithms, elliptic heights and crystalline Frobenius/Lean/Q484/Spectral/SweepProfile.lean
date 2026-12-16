import Q484.Spectral.SweepPatterns

namespace Q484.Spectral
open Finset
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I]

def sweepMultiplicity (w : C → I → Fin 3) (c : C) (j : Fin 3) :
    Fin (Fintype.card I + 1) :=
  ⟨(univ.filter fun i => w c i = j).card, Nat.lt_succ_of_le (card_le_univ _)⟩

theorem sweepProfileCount (W : Finset (C → I → Fin 3)) (R r : ℕ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3) :
    (W.image sweepMultiplicity).card ≤ (R^3+1)^(3*R^r) := by
  refine (card_le_univ _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    hI, hC, pow_mul]

theorem sweepProfileSum {M : Type*} [AddCommMonoid M]
    (W : Finset (C → I → Fin 3)) (f : (C → I → Fin 3) → M) :
    (∑ p ∈ W.image sweepMultiplicity,
      ∑ w ∈ W.filter (fun w => sweepMultiplicity w = p), f w) = ∑ w ∈ W, f w := by
  exact sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem _ hw) _

theorem sweepProfileCorrections (w : C → I → Fin 3) (c : C) :
    correctionCount (w c) =
      (sweepMultiplicity w c 1).val + (sweepMultiplicity w c 2).val := by
  classical
  have h : (univ.filter fun i => w c i ≠ 0) =
      (univ.filter fun i => w c i = 1) ∪ (univ.filter fun i => w c i = 2) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  unfold correctionCount
  rw [h, card_union_of_disjoint]
  · rfl
  · exact disjoint_left.mpr fun i hi hj => by
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega

noncomputable def sweepFraction {n : ℕ} (p : C → Fin 3 → Fin (n+1)) (c : C) : ℝ :=
  ((p c 1).val + (p c 2).val : ℝ) / n

theorem sweepFraction_spec [Nonempty I] (w : C → I → Fin 3) (c : C) :
    sweepFraction (sweepMultiplicity w) c ∈ Set.Icc (0 : ℝ) 1 ∧
      (correctionCount (w c) : ℝ) =
        Fintype.card I * sweepFraction (sweepMultiplicity w) c := by
  have h : (correctionCount (w c) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (show correctionCount (w c) ≤ Fintype.card I from card_le_univ _)
  have hi : (0 : ℝ) < Fintype.card I := by positivity
  unfold sweepFraction
  rw [← Nat.cast_add, ← sweepProfileCorrections]
  refine ⟨⟨by positivity, (div_le_iff₀ hi).mpr (by simpa using h)⟩, ?_⟩
  rw [mul_div_cancel₀ _ hi.ne']

theorem sweepProfileAverage [Nonempty C] [Nonempty I]
    (W : Finset (C → I → Fin 3)) (l u : ℝ)
    (hl : ∀ w ∈ W, (∑ c, ((sweepMultiplicity w c 1).val : ℝ)) ≤
      l * (Fintype.card I * Fintype.card C : ℝ))
    (hu : ∀ w ∈ W, (∑ c, ((sweepMultiplicity w c 2).val : ℝ)) ≤
      u * (Fintype.card I * Fintype.card C : ℝ))
    (p : C → Fin 3 → Fin (Fintype.card I+1)) (hp : p ∈ W.image sweepMultiplicity) :
    (∑ c, sweepFraction p c) / Fintype.card C ≤ l + u := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
  unfold sweepFraction
  rw [← sum_div, sum_add_distrib, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact (add_le_add (hl w hw) (hu w hw)).trans_eq (by ring)

end Q484.Spectral
