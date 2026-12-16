import Q484.Tubes.Atlas
import Q484.Tubes.Cells
import Q484.Tubes.Decay

namespace Q484.Tubes
open MeasureTheory

theorem grid_decay {d : ℕ} {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (f : (Fin d → ℝ) → ℝ) (L D A : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (b : ι → Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f)
    (cover : Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) ⊆ ⋃ i, (b i).domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ y, dist (fun k => (e i k).val / (N : ℝ)) y ≤ D * η ∧ f y ≤ η) →
      (s.card : ℝ) / (N : ℝ)^d ≤ K * (R ^ A)⁻¹ := by
  obtain ⟨c, K, hc, hK, h⟩ := atlasDecay Finset.univ
    (fun i => (b i).cost) (fun i => 2 / (b i).unit) (fun _ => L) (fun _ => D)
    (fun i => ((b i).order : ℝ)) A hA (fun i _ => (b i).cost_nonneg)
    (fun i _ => div_nonneg (by norm_num) (b i).unit_pos.le)
    (fun _ _ => hL) (fun _ _ => hD) (fun i _ => by exact_mod_cast (b i).pos)
  refine ⟨c, K, hc, hK, ?_⟩
  intro N R η hN hR he hmesh G e s hs
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hmesh
  have enlarge : ∀ i ∈ s, ∃ y, dist (fun k => (e i k).val / (N : ℝ)) y ≤ D * (R ^ c)⁻¹ ∧ f y ≤ (R ^ c)⁻¹ := by
    intro i hi
    obtain ⟨y, hy, hf⟩ := hs i hi
    exact ⟨y, hy.trans (mul_le_mul_of_nonneg_left he hD), hf.trans he⟩
  have hwide := hη.trans_le he
  refine le_trans ?_ (h R (N : ℝ) _ hR rfl (by positivity) (hmesh.trans he))
  refine archGrid_bad_fraction hN e f L (D * (R ^ c)⁻¹) (R ^ c)⁻¹ hL hlip s enlarge _ ?_ ?_
  · apply Finset.sum_nonneg
    intro i _
    have hu := (b i).unit_pos
    exact mul_nonneg (b i).cost_nonneg (Real.rpow_nonneg (by positivity) _)
  · exact atlas_bound b _ cover (by positivity)

end Q484.Tubes

