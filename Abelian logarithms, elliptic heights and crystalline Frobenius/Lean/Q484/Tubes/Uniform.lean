import Q484.Tubes.Cover
import Q484.Tubes.Phase
import Q484.Tubes.Decay

namespace Q484.Tubes
open MeasureTheory

/-- A single compact atlas and one exponent for every bounded marked phase. -/
theorem uniform_phase {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (B L D A : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ b : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior b.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ p : Fin d → ℝ, (∀ k, |p k| ≤ B) →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ y, dist ((fun k => (e i k).val / (N : ℝ)) + p) y ≤ D * η ∧ f y ≤ η) →
      (s.card : ℝ) / (N : ℝ)^d ≤ K * (R ^ A)⁻¹ := by
  classical
  obtain ⟨t, ht⟩ := finite_boxes isCompact_Icc localBox
  let b := fun i : ↥t => i.val
  obtain ⟨c, K, hc, hK, h⟩ := atlasDecay Finset.univ
    (fun i => (b i).cost) (fun i => 2 / (b i).unit) (fun _ => L) (fun _ => D)
    (fun i => ((b i).order : ℝ)) A hA (fun i _ => (b i).cost_nonneg)
    (fun i _ => div_nonneg (by norm_num) (b i).unit_pos.le)
    (fun _ _ => hL) (fun _ _ => hD) (fun i _ => by exact_mod_cast (b i).pos)
  refine ⟨c, K, hc, hK, ?_⟩
  intro N R η hN hR he hmesh p hp G e s hs
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hmesh
  have cover : {x | x - p ∈ Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)} ⊆
      ⋃ i : ↥t, (b i).domain := by
    intro x hx
    apply ht
    have bounds (k : Fin d) : -B ≤ x k ∧ x k ≤ 1+B := by
      have he' : 0 ≤ x k - p k ∧ x k - p k < 1 := hx k (Set.mem_univ k)
      have hp' := abs_le.mp (hp k)
      constructor <;> linarith
    exact ⟨fun k => (bounds k).1, fun k => (bounds k).2⟩
  have enlarge : ∀ i ∈ s, ∃ y, dist ((fun k => (e i k).val / (N : ℝ)) + p) y ≤ D * (R ^ c)⁻¹ ∧ f y ≤ (R ^ c)⁻¹ := by
    intro i hi
    obtain ⟨y, hy, hf⟩ := hs i hi
    exact ⟨y, hy.trans (mul_le_mul_of_nonneg_left he hD), hf.trans he⟩
  have hwide := hη.trans_le he
  refine le_trans ?_ (h R (N : ℝ) _ hR rfl (by positivity) (hmesh.trans he))
  refine phase_fraction hN e p f L (D * (R ^ c)⁻¹) (R ^ c)⁻¹ hL hlip s enlarge _ ?_ ?_
  · apply Finset.sum_nonneg
    intro i _
    have hu := (b i).unit_pos
    exact mul_nonneg (b i).cost_nonneg (Real.rpow_nonneg (by positivity) _)
  · exact atlas_bound b _ cover (by positivity)

end Q484.Tubes

