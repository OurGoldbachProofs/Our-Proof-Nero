import Q484.FourierCut.GridLift

namespace Q484.Smooth
open Q484.FourierCut

theorem fourierPullback {d N : ℕ} {G I : Type} (e : G ≃ I)
    (x : I → Fin d → Fin N) (bad : Finset I)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ i ∉ bad, 3 * η ≤ Metric.infDist (gridPoint (x i)) Ωᶜ) :
    (bad.map e.symm.toEmbedding).card = bad.card ∧
      ∀ g ∉ bad.map e.symm.toEmbedding, 3 * η ≤ Metric.infDist (gridPoint (x (e g))) Ωᶜ := by
  refine ⟨Finset.card_map _, fun g hg => hpoint (e g) fun he => hg ?_⟩
  exact Finset.mem_map.mpr ⟨e g, he, e.symm_apply_apply g⟩

theorem fourierUnion {d N : ℕ} {G : Type} [Fintype G] [DecidableEq G] (e : G ≃ G)
    (x : G → Fin d → Fin N) (bad chart : Finset G) {r : ℕ}
    (hb : bad.card * r ^ 40 ≤ Fintype.card G) (hc : chart.card * r ^ 40 ≤ Fintype.card G)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ i ∉ bad, 3 * η ≤ Metric.infDist (gridPoint (x i)) Ωᶜ)
    {keep : G → Prop} (hk : ∀ i ∉ chart, keep i) :
    let omitSet := bad.map e.symm.toEmbedding ∪ chart
    omitSet.card * r ^ 40 ≤ 2 * Fintype.card G ∧
    (∀ g ∉ omitSet, 3 * η ≤ Metric.infDist (gridPoint (x (e g))) Ωᶜ) ∧
    (∀ g ∉ omitSet, keep g) ∧ (∀ g ∉ omitSet, e g ∉ bad) := by
  intro omitSet
  obtain ⟨hc₁,hp⟩ := fourierPullback e x bad hpoint
  refine ⟨?_, fun g hg => hp g (fun h => hg (Finset.mem_union_left _ h)),
    fun g hg => hk g (fun h => hg (Finset.mem_union_right _ h)), ?_⟩
  · refine (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans ?_
    rw [hc₁, Nat.add_mul, two_mul]
    exact Nat.add_le_add hb hc
  · exact fun g hg he => hg (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨e g, he, e.symm_apply_apply g⟩))

end Q484.Smooth


