import Q484.JointCrystal.CurveBoxChartPoints

namespace Q484.JointCrystal
open Q484.Crystal Q484.Scales Q484.Height Finset Filter
open scoped Classical
noncomputable section

variable {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I))
    {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)

def curveBoxAuxKeep (x : Fin d → ZMod N) : Prop :=
  ∀ b, curveBoxPair h b x ≠ 0

theorem curveBoxTorsion_zero (v : Fin 2 → ZMod N) :
    curveBoxTorsion β v = 0 ↔ v = 0 := by
  have hz : curveBoxTorsion β 0 = 0 := by
    change (β.symm 0).val = 0
    rw [map_zero]
    rfl
  exact ⟨fun hv => curveBoxTorsion_injective β (hv.trans hz.symm), fun hv => hv ▸ hz⟩

theorem curveBoxPole_zero (i : I) (a : A) :
    a ∈ curveBoxPoles (fun _ => (0 : A)) i ↔ a = 0 := by
  constructor
  · intro ha
    rcases mem_insert.mp ha with hz | hu
    · exact hz
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨_,_,rfl⟩ := mem_image.mp hu
      rfl
    · obtain ⟨_,_,rfl⟩ := mem_image.mp hu
      exact neg_zero
  · intro ha
    exact mem_insert.mpr (.inl ha)

theorem curveBoxAuxKeep_iff (x : Fin d → ZMod N) :
    curveBoxAuxKeep h x ↔ curveBoxPointKeep h β₀ β (fun _ => 0) (fun _ => 0) x := by
  simp only [curveBoxPointKeep, curveBoxMarkedPoint, smul_zero, zero_add, curveBoxPole_zero,
    ne_eq, curveBoxTorsion_zero, neg_eq_zero]
  constructor
  · intro hx
    exact ⟨fun i => hx (.inl i),fun j => hx (.inr (.inl j)),fun j => hx (.inr (.inr j))⟩
  · rintro ⟨hl,hm,hf⟩ (i | (j | j))
    · exact hl i
    · exact hm j
    · exact hf j

theorem curveBoxAuxChart {m aux : ℕ → ℕ} (scale : PaperScale m aux) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n], ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x, x ∉ chart ↔ curveBoxAuxKeep h x := by
  filter_upwards [curveBoxChart h scale hk 1] with i run
  intro n hn
  obtain ⟨chart,hc,keep⟩ := run (fun _ _ => {0}) (by simp)
  refine ⟨univ.filter (fun x => ¬curveBoxAuxKeep h x), ?_, by simp⟩
  apply le_trans _ hc
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  by_contra hx'
  exact (mem_filter.mp hx).2 (fun b hb => keep x hx' b (mem_singleton.mpr hb))

theorem curveBoxJointChart {m aux : ℕ → ℕ} (scale : PaperScale m aux) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n] {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀]
        (b₀ : killedBy n E₀ ≃+ ZMod n × ZMod n) (b : killedBy n E ≃+ ZMod n × ZMod n)
        (q p : I → E),
      ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x, x ∉ chart ↔ curveBoxPointKeep h b₀ b q p x ∧ curveBoxAuxKeep h x := by
  filter_upwards [curveBoxChart h scale hk (2 * Fintype.card I + 1 + 1)] with i run
  intro n hn E E₀ _ _ b₀ b q p
  obtain ⟨chart,hc,keep⟩ := run (fun j a => insert 0 (curveBoxFailures b₀ b q p j a))
    (fun j a => (card_insert_le _ _).trans (Nat.add_le_add_right (curveBoxFailures_card b₀ b q p j a) 1))
  refine ⟨univ.filter (fun x => ¬(curveBoxPointKeep h b₀ b q p x ∧ curveBoxAuxKeep h x)), ?_, by simp⟩
  apply le_trans _ hc
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  by_contra hx'
  apply (mem_filter.mp hx).2
  rw [curveBoxPointKeep_iff]
  exact ⟨fun j hj => keep x hx' j (mem_insert.mpr (.inr hj)),
    fun j hj => keep x hx' j (mem_insert.mpr (.inl hj))⟩

end
end Q484.JointCrystal
