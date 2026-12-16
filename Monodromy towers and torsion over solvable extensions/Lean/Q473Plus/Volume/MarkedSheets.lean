import Q473Plus.Volume.LatticeRay
import Q473Plus.Volume.LocalExtension
import Q473Plus.Volume.Sheets

namespace Q473Plus.Volume

variable {G H : Type*} [AddCommGroup G] [Group H]

theorem Ray.marked_iff_index (r : Ray) (ε : ℚ) (e s : ℕ)
    (he : r.e = e) (hf : r.finiteRay ↔ s ≠ 0)
    (ho : r.finiteRay → r.order = s) :
    r.marked ε ↔ ε * r.length < 1 ∧
      MarkedIndex s ((ε * r.length : ℚ) : ℝ) e := by
  classical
  have hp : 0 < e := by
    have h := r.index_pos
    rw [he] at h
    have h' : 1 ≤ e := by exact_mod_cast h
    omega
  unfold Ray.marked MarkedIndex
  by_cases h : r.finiteRay
  · rw [if_pos h, ho h, he]
    simp only [hp, hf.mp h, false_and, or_false, true_and, Nat.cast_lt]
  · have hz : s = 0 := by simpa using mt hf.mpr h
    rw [if_neg h, he, hz, mul_right_comm ε (e : ℚ) r.length]
    simp only [hp, Nat.not_lt_zero, false_or, true_and]
    norm_cast

/-- The test is independent of the chosen sheet of the connected chart. -/
theorem Ray.marked_iff_sheet (r : Ray) (ε : ℚ) (s : ℕ)
    (L : AddSubgroup G) (v : G) (x : G ⧸ L)
    (he : r.e = addOrderOf (v : G ⧸ L))
    (hf : r.finiteRay ↔ s ≠ 0) (ho : r.finiteRay → r.order = s) :
    r.marked ε ↔ ε * r.length < 1 ∧
      MarkedIndex s ((ε * r.length : ℚ) : ℝ)
        (Function.minimalPeriod (Equiv.addLeft (v : G ⧸ L)) x) := by
  rw [ray_translation_period]
  exact r.marked_iff_index ε _ s he hf ho

theorem translation_fixed_on_image {S : Type*} (σ : Equiv.Perm S)
    (L : AddSubgroup G) (v : G) (ι : (G ⧸ L) → S)
    (step : ∀ x, σ (ι x) = ι ((v : G ⧸ L) + x)) (x : G ⧸ L) :
    (σ ^ addOrderOf (v : G ⧸ L)) (ι x) = ι x := by
  have h : Function.Semiconj ι (Equiv.addLeft (v : G ⧸ L)) σ :=
    fun y => (step y).symm
  have hp := (ray_translation_return L v x _).mpr
    ((ray_mem_iff_dvd L v (addOrderOf (v : G ⧸ L))).mpr dvd_rfl)
  change (Equiv.addLeft (v : G ⧸ L))^[addOrderOf (v : G ⧸ L)] x = x at hp
  rw [Equiv.Perm.coe_pow, ← h.iterate_right _ x, hp]

/-- A common list for the ray, independent of the number of local charts.
The maps need only cover each component's sheets. -/
theorem markedTranslationCount_le {C S : Type*} [Fintype S]
    (T : H) (ε length : ℚ) (hw : 0 < ε * length)
    (v : G) (L : C → AddSubgroup G) (r : C → Ray)
    (marked : Finset C) (sheets : C → Finset S) (deg : C → ℕ)
    (σ : Equiv.Perm S) (ι : ∀ c, (G ⧸ L c) → S)
    (hdis : (marked : Set C).PairwiseDisjoint sheets)
    (hcard : ∀ c ∈ marked, (sheets c).card = addOrderOf (v : G ⧸ L c) * deg c)
    (cover : ∀ c ∈ marked, ∀ y ∈ sheets c, ∃ x, ι c x = y)
    (step : ∀ c ∈ marked, ∀ x, σ (ι c x) = ι c ((v : G ⧸ L c) + x))
    (hmark : ∀ c ∈ marked, (r c).marked ε)
    (hl : ∀ c ∈ marked, (r c).length = length)
    (he : ∀ c ∈ marked, (r c).e = addOrderOf (v : G ⧸ L c))
    (hf : ∀ c ∈ marked, (r c).finiteRay ↔ orderOf T ≠ 0)
    (ho : ∀ c ∈ marked, (r c).finiteRay → (r c).order = orderOf T) :
    ∃ powers : Finset ℕ, (∀ a ∈ powers, 0 < a ∧ T ^ a ≠ 1) ∧
      (∑ c ∈ marked, addOrderOf (v : G ⧸ L c) * deg c) ≤
        ∑ a ∈ powers, (fixedSheets σ a).card := by
  have hw' : 0 < ((ε * length : ℚ) : ℝ) := by exact_mod_cast hw
  obtain ⟨powers, good, mem⟩ := markedPowers_finite T hw'
  refine ⟨powers, good, markedSheetCount_le marked sheets
    (fun c => addOrderOf (v : G ⧸ L c)) deg σ powers hdis hcard ?_ ?_⟩
  · intro c hc y hy
    obtain ⟨x, rfl⟩ := cover c hc y hy
    exact translation_fixed_on_image σ (L c) v (ι c) (step c hc) x
  · intro c hc
    apply mem
    have h := ((r c).marked_iff_index ε _ _ (he c hc) (hf c hc) (ho c hc)).mp
      (hmark c hc)
    rw [hl c hc] at h
    exact h.2

end Q473Plus.Volume
