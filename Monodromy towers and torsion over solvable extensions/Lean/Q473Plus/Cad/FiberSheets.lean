import Q473Plus.Cad.VolumeBridge

open MeasureTheory Filter Set Topology Q473Plus.Volume

namespace Q473Plus.Cad

theorem sheets_equiv {Y Z : Type*} [Fintype Y] [Fintype Z] (e : Y ≃ Z)
    (f : Equiv.Perm Y) (g : Equiv.Perm Z) (he : ∀ y, e (f y) = g (e y)) (a : ℕ) :
    (fixedSheets f a).card = (fixedSheets g a).card := by
  classical
  have h (n : ℕ) (y : Y) : e ((f ^ n) y) = (g ^ n) (e y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, he, ih]
  apply Finset.card_equiv e
  intro y
  simp only [fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and, ← h,
    e.injective.eq_iff]

theorem fiber_sheet_limit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (hm : Antitone T)
    (γ : G) (a : ℕ) (Y : ℕ → Type*) [∀ j, Fintype (Y j)]
    (e : ∀ j, Y j ≃ G ⧸ T j) (f : ∀ j, Equiv.Perm (Y j))
    (he : ∀ j y, e j (f j y) = γ • e j y) :
    Tendsto (fun j => ((fixedSheets (f j) a).card : ℝ) / Fintype.card (Y j))
      atTop (𝓝 (μ (conjugacyEvent (γ ^ a) (⋂ j, (T j : Set G)))).toReal) := by
  apply (volume_sheet_limit μ hi T hc hm γ a).congr'
  filter_upwards with j
  rw [sheets_equiv (e j) (f j) (MulAction.toPermHom G (G ⧸ T j) γ) (he j) a,
    Fintype.card_congr (e j)]

end Q473Plus.Cad
