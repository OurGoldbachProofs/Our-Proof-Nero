import Q484.JointCrystal.CurveBoxChart
import Q484.JointCrystal.CurveModel

namespace Q484.JointCrystal
open Q484.Crystal Q484.Scales Q484.Height Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I))
    {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (Q P : I → A)

def curveBoxTorsion (v : Fin 2 → ZMod N) : A :=
  (β.symm (v 0,v 1)).val

theorem curveBoxTorsion_injective : Function.Injective (curveBoxTorsion β) := by
  intro v w hv
  have he : (v 0,v 1) = (w 0,w 1) := β.symm.injective (Subtype.ext hv)
  funext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

def curveBoxPoles (i : I) : Finset A :=
  insert 0 (((univ.filter (i ≤ ·)).image P) ∪ ((univ.filter (i ≤ ·)).image (fun j => -P j)))

theorem curveBoxPoles_card (i : I) :
    (curveBoxPoles P i).card ≤ 2 * Fintype.card I + 1 := by
  have hi : (univ.filter (i ≤ ·)).card ≤ Fintype.card I := card_le_univ _
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hi) (card_image_le.trans hi))

def curveBoxMarkedPoint (i : I) (a : ZMod N) (v : Fin 2 → ZMod N) : A :=
  a.val • Q i + curveBoxTorsion β (-v)

def curveBoxFailures (b : CurveBoxBlock I) (a : ZMod N) : Finset (Fin 2 → ZMod N) :=
  match b with
  | .inl i => univ.filter fun v => curveBoxMarkedPoint β Q i a v ∈ curveBoxPoles P i
  | .inr (.inl _) => univ.filter fun v => curveBoxTorsion β v = 0
  | .inr (.inr _) => univ.filter fun v => curveBoxTorsion β₀ v = 0

theorem curveBoxFailures_card (b : CurveBoxBlock I) (a : ZMod N) :
    (curveBoxFailures β₀ β Q P b a).card ≤ 2 * Fintype.card I + 1 := by
  rcases b with i | (j | j)
  · have inj : Function.Injective (curveBoxMarkedPoint β Q i a) := by
      intro v w hv
      exact neg_injective (curveBoxTorsion_injective β (add_left_cancel hv))
    apply le_trans _ (curveBoxPoles_card P i)
    exact card_le_card_of_injOn _ (fun _ hv => (mem_filter.mp hv).2) inj.injOn
  · have sub : curveBoxFailures β₀ β Q P (.inr (.inl j)) a ⊆ {0} := by
      intro v hv
      apply mem_singleton.mpr
      apply curveBoxTorsion_injective β
      have he : curveBoxTorsion β v = 0 := (mem_filter.mp hv).2
      rw [he]
      change 0 = (β.symm 0).val
      rw [map_zero]
      rfl
    exact (card_le_card sub).trans (by simp)
  · have sub : curveBoxFailures β₀ β Q P (.inr (.inr j)) a ⊆ {0} := by
      intro v hv
      apply mem_singleton.mpr
      apply curveBoxTorsion_injective β₀
      have he : curveBoxTorsion β₀ v = 0 := (mem_filter.mp hv).2
      rw [he]
      change 0 = (β₀.symm 0).val
      rw [map_zero]
      rfl
    exact (card_le_card sub).trans (by simp)

def curveBoxPointKeep (x : Fin d → ZMod N) : Prop :=
  (∀ i, curveBoxMarkedPoint β Q i (x (h.symm .scalar)) (curveBoxPair h (.inl i) x) ∉
    curveBoxPoles P i) ∧
  (∀ j, curveBoxTorsion β (curveBoxPair h (.inr (.inl j)) x) ≠ 0) ∧
  (∀ j, curveBoxTorsion β₀ (curveBoxPair h (.inr (.inr j)) x) ≠ 0)

theorem curveBoxPointKeep_iff (x : Fin d → ZMod N) :
    curveBoxPointKeep h β₀ β Q P x ↔ curveBoxChartKeep h (curveBoxFailures β₀ β Q P) x := by
  constructor
  · rintro ⟨hl,hm,hf⟩ (i | (j | j)) hx
    · exact hl i (mem_filter.mp hx).2
    · exact hm j (mem_filter.mp hx).2
    · exact hf j (mem_filter.mp hx).2
  · intro hx
    exact ⟨fun i hi => hx (.inl i) (mem_filter.mpr ⟨mem_univ _,hi⟩),
      fun j hj => hx (.inr (.inl j)) (mem_filter.mpr ⟨mem_univ _,hj⟩),
      fun j hj => hx (.inr (.inr j)) (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem curveBoxPointChart {m aux : ℕ → ℕ} (scale : PaperScale m aux) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n] {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀]
        (b₀ : killedBy n E₀ ≃+ ZMod n × ZMod n) (b : killedBy n E ≃+ ZMod n × ZMod n)
        (q p : I → E),
      ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x, x ∉ chart ↔ curveBoxPointKeep h b₀ b q p x := by
  filter_upwards [curveBoxChart h scale hk (2 * Fintype.card I + 1)] with i run
  intro n hn E E₀ _ _ b₀ b q p
  obtain ⟨chart,hc,keep⟩ := run _ (curveBoxFailures_card b₀ b q p)
  refine ⟨univ.filter (fun x => ¬curveBoxPointKeep h b₀ b q p x), ?_, by simp⟩
  apply le_trans _ hc
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  by_contra hx'
  exact (mem_filter.mp hx).2 ((curveBoxPointKeep_iff h b₀ b q p x).mpr (keep x hx'))

end
end Q484.JointCrystal
