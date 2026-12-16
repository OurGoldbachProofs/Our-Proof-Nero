import Q473Plus.Volume.Sheets

open Filter Topology

namespace Q473Plus.Volume

/-- A transverse disc has one cycle for each point of the reduced fibre. -/
def cycleSheets {S : Type*} {e deg : ℕ} (ι : (Fin e × Fin deg) ↪ S) : Finset S :=
  Finset.univ.map ι

theorem cycleSheets_card {S : Type*} {e deg : ℕ} (ι : (Fin e × Fin deg) ↪ S) :
    (cycleSheets ι).card = e * deg := by
  simp [cycleSheets, Fintype.card_prod]

open Fin.CommRing in
theorem cycleSheets_fixed {S : Type*} {e deg : ℕ} [NeZero e]
    (ι : (Fin e × Fin deg) ↪ S) (σ : Equiv.Perm S)
    (step : ∀ i j, σ (ι (i, j)) = ι (i + 1, j)) :
    ∀ x ∈ cycleSheets ι, (σ ^ e) x = x := by
  intro x hx
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp hx
  have orbit (a : ℕ) : (σ ^ a) (ι (i, j)) = ι (i + (a : Fin e), j) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, step, Nat.cast_succ, add_assoc]
  simpa only [Fin.natCast_self, add_zero] using orbit e

theorem cycleSheets_disjoint {C S : Type*} {e deg : C → ℕ}
    (marked : Finset C) (ι : ∀ c, (Fin (e c) × Fin (deg c)) ↪ S)
    (separate : ∀ c ∈ marked, ∀ b ∈ marked, c ≠ b →
      ∀ i j, ι c i ≠ ι b j) :
    (marked : Set C).PairwiseDisjoint (fun c => cycleSheets (ι c)) := by
  intro c hc b hb hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
  exact separate c hc b hb hne i j hj.symm

theorem markedCycleCount_le {C S : Type*} [Fintype S]
    (marked : Finset C) (e deg : C → ℕ) [∀ c, NeZero (e c)]
    (ι : ∀ c, (Fin (e c) × Fin (deg c)) ↪ S)
    (σ : Equiv.Perm S) (powers : Finset ℕ)
    (separate : ∀ c ∈ marked, ∀ b ∈ marked, c ≠ b →
      ∀ i j, ι c i ≠ ι b j)
    (step : ∀ c ∈ marked, ∀ i j, σ (ι c (i, j)) = ι c (i + 1, j))
    (hp : ∀ c ∈ marked, e c ∈ powers) :
    ∑ c ∈ marked, e c * deg c ≤ ∑ a ∈ powers, (fixedSheets σ a).card :=
  markedSheetCount_le marked (fun c => cycleSheets (ι c)) e deg σ powers
    (cycleSheets_disjoint marked ι separate) (fun c _ => cycleSheets_card (ι c))
    (fun c hc => cycleSheets_fixed (ι c) σ (step c hc)) hp

theorem markedCycleRatio_tendsto_zero {G : Type*} [Group G] (T : G)
    {weight : ℝ} (hw : 0 < weight)
    {C S : ℕ → Type*} [∀ n, Fintype (S n)]
    (marked : ∀ n, Finset (C n)) (e deg : ∀ n, C n → ℕ)
    [∀ n c, NeZero (e n c)]
    (ι : ∀ n c, (Fin (e n c) × Fin (deg n c)) ↪ S n)
    (σ : ∀ n, Equiv.Perm (S n)) (d : ℕ → ℕ)
    (separate : ∀ n, ∀ c ∈ marked n, ∀ b ∈ marked n, c ≠ b →
      ∀ i j, ι n c i ≠ ι n b j)
    (step : ∀ n, ∀ c ∈ marked n, ∀ i j, σ n (ι n c (i, j)) = ι n c (i + 1, j))
    (hmark : ∀ n c, c ∈ marked n → MarkedIndex (orderOf T) weight (e n c))
    (hfix : ∀ a : ℕ, 0 < a → T ^ a ≠ 1 →
      Tendsto (fun n => ((fixedSheets (σ n) a).card : ℝ) / d n) atTop (𝓝 0)) :
    Tendsto (fun n => ((∑ c ∈ marked n, e n c * deg n c : ℕ) : ℝ) / d n)
      atTop (𝓝 0) :=
  markedSheetRatio_tendsto_zero T hw marked (fun n c => cycleSheets (ι n c))
    e deg σ d (fun n => cycleSheets_disjoint (marked n) (ι n) (separate n))
    (fun n c _ => cycleSheets_card (ι n c))
    (fun n c hc => cycleSheets_fixed (ι n c) (σ n) (step n c hc)) hmark hfix

end Q473Plus.Volume
