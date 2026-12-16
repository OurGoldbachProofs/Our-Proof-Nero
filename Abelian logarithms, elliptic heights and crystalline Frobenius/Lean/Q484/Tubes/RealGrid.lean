import Q484.Tubes.RealAtlas
import Q484.Tubes.Rows

namespace Q484.Tubes
open MeasureTheory

/-- Restrict to finitely many prepared charts using compactness of the
closed fundamental cube, before choosing any grid or scale. -/
theorem real_finite_boxes {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [MeasurableSpace X] {μ : Measure Y} {f : Y → ℝ} {K : Set Y}
    (hk : IsCompact K)
    (localBox : ∀ y ∈ K, ∃ b : RealBox μ X f, y ∈ interior b.domain) :
    ∃ (s : Finset (RealBox μ X f)), K ⊆ ⋃ b : ↥s, b.val.domain := by
  classical
  have hc : K ⊆ ⋃ b : RealBox μ X f, interior b.domain :=
    fun y hy => Set.mem_iUnion.mpr (localBox y hy)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover
    (fun b : RealBox μ X f => interior b.domain) (fun _ => isOpen_interior) hc
  refine ⟨s, ?_⟩
  intro y hy
  obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩, interior_subset h⟩

/-- A single compact atlas and one exponent for every bounded marked phase. -/
theorem real_uniform_phase {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (B L D A : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ b : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior b.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ p : Fin d → ℝ, (∀ k, |p k| ≤ B) →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ y, dist ((fun k => (e i k).val / (N : ℝ)) + p) y ≤ D * η ∧ f y ≤ η) →
      (s.card : ℝ) / (N : ℝ)^d ≤ K * (R ^ A)⁻¹ := by
  classical
  obtain ⟨t, ht⟩ := real_finite_boxes isCompact_Icc localBox
  let b := fun i : ↥t => i.val
  obtain ⟨c, K, hc, hK, h⟩ := atlasDecay Finset.univ
    (fun i => (b i).cost) (fun i => 2 / (b i).unit) (fun _ => L) (fun _ => D)
    (fun i => 2 * ((b i).order : ℝ)) A hA (fun i _ => (b i).cost_nonneg)
    (fun i _ => div_nonneg (by norm_num) (b i).unit_pos.le)
    (fun _ _ => hL) (fun _ _ => hD) (fun i _ => mul_pos (by norm_num) (by exact_mod_cast (b i).pos))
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
  · have hexp (u : ℝ) : 2 / (2 * u) = 1 / u := by
      rw [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one, one_div]
    simp only [hexp]
    exact real_atlas_bound b _ cover (by positivity)

/-- A row may approach a pole by changing both its marked label and its
base labels. The bound is uniform in the marked label and all grid orders. -/
theorem real_marked_grid {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ chart : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
      (∀ i ∈ s, ∃ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ η ∧
        dist (fun k => (e i k).val / (N : ℝ)) y ≤ η ∧ f (y + t • b) ≤ η) →
      s.card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  obtain ⟨c,K,hc,hK,h⟩ := real_uniform_phase f B L (1+B) A hL (by positivity) hA hlip localBox
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm a ha G e s hs
  refine shift_count hN s (h N R η hN hR he hm (a • b)
    (marked_phase_bound b a B hb ha) G e s ?_)
  intro i hi
  obtain ⟨y,t,ht,hy,hf⟩ := hs i hi
  exact ⟨y + t • b, marked_displacement b _ y a t η B hb hB ht hy, hf⟩

theorem real_polarRows_card {d : ℕ} {X : Type*} [MeasurableSpace X]
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localBox : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ chart : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (G : Type) [Fintype G] (e : G ≃ (Fin d → Fin N)),
      (polarRows e f b a η).card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := real_marked_grid f b B L A hb hB hL hA hlip localBox
  refine ⟨c,K,hc,hK,?_⟩
  intro N R η hN hR he hm a ha G _ e
  exact h N R η hN hR he hm a ha G e _ fun _ hi => (Finset.mem_filter.mp hi).2

end Q484.Tubes
