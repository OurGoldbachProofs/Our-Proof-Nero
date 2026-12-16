import Q484.Local.ArchTube

namespace Q484.Local
open MeasureTheory
open scoped ENNReal

variable {d N : ℕ}

noncomputable def archCubeCell (i : Fin d → Fin N) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k => Set.Ico ((i k).val / (N : ℝ)) (((i k).val + 1 : ℝ) / N)

lemma archCubeCell_mem (i : Fin d → Fin N) (x : Fin d → ℝ) :
    x ∈ archCubeCell i ↔ ∀ k, (i k).val / (N : ℝ) ≤ x k ∧
      x k < ((i k).val + 1 : ℝ) / N := by
  simp [archCubeCell, Set.mem_pi]

lemma archCubeCell_measurable (i : Fin d → Fin N) :
    MeasurableSet (archCubeCell i) := by
  exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

lemma archCubeCell_disjoint (i j : Fin d → Fin N) (hne : i ≠ j) :
    Disjoint (archCubeCell i) (archCubeCell j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply hne
  funext k
  have a := (archCubeCell_mem i x).mp hi k
  have b := (archCubeCell_mem j x).mp hj k
  have hp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (i k).isLt
  have h₁ := (div_lt_div_iff_of_pos_right hp).mp (a.1.trans_lt b.2)
  have h₂ := (div_lt_div_iff_of_pos_right hp).mp (b.1.trans_lt a.2)
  have h₃ : (i k).val < (j k).val + 1 := by exact_mod_cast h₁
  have h₄ : (j k).val < (i k).val + 1 := by exact_mod_cast h₂
  exact Fin.ext (by omega)

lemma archCubeCell_volume (i : Fin d → Fin N) :
    Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) (archCubeCell i) =
      (ENNReal.ofReal (1 / (N : ℝ))) ^ d := by
  unfold archCubeCell
  rw [Measure.pi_pi]
  simp only [Real.volume_Ico, ← sub_div, add_sub_cancel_left]
  simp

lemma archCubeCell_cover (hN : 0 < N) :
    (⋃ i : Fin d → Fin N, archCubeCell i) =
      Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  ext x
  simp only [Set.mem_iUnion, archCubeCell_mem, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Ico]
  constructor
  · rintro ⟨i, hi⟩ k
    refine ⟨le_trans (by positivity) (hi k).1, (hi k).2.trans_le ?_⟩
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast (show (i k).val + 1 ≤ N from (i k).isLt)
  · intro hx
    have hfloor (k : Fin d) : ⌊x k * N⌋₊ < N := by
      apply (Nat.floor_lt (mul_nonneg (hx k).1 hp.le)).mpr
      simpa using mul_lt_mul_of_pos_right (hx k).2 hp
    refine ⟨fun k => ⟨_, hfloor k⟩, ?_⟩
    intro k
    rw [div_le_iff₀ hp, lt_div_iff₀ hp]
    exact ⟨Nat.floor_le (mul_nonneg (hx k).1 hp.le), Nat.lt_floor_add_one _⟩

lemma archCubeCell_radius (i : Fin d → Fin N) (x : Fin d → ℝ)
    (hx : x ∈ archCubeCell i) :
    dist x (fun k => (i k).val / (N : ℝ)) ≤ 1 / (N : ℝ) := by
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))).mpr
  intro k
  obtain ⟨hl, hu⟩ := (archCubeCell_mem i x).mp hx k
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
  rw [add_div] at hu
  linarith

theorem archGrid_tube_count (f : (Fin d → ℝ) → ℝ) (L δ η : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (s : Finset (Fin d → Fin N))
    (hs : ∀ i ∈ s, ∃ y, dist (fun k => (i k).val / (N : ℝ)) y ≤ δ ∧ f y ≤ η) :
    (s.card : ℝ≥0∞) * (ENNReal.ofReal (1 / (N : ℝ))) ^ d ≤
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
        {x | f x ≤ η + L * (1 / (N : ℝ) + δ)} := by
  exact arch_tube_count _ archCubeCell (fun i k => (i k).val / (N : ℝ))
    archCubeCell_measurable archCubeCell_disjoint _
    (fun i => (archCubeCell_volume i).ge) f L _ δ η hL hlip archCubeCell_radius s hs

end Q484.Local
