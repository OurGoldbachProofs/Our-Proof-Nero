import Q484.JointCrystal.CurveBoxChartAux
import Q484.JointCrystal.CurveBoxRegister

namespace Q484.JointCrystal
open Q484.Crystal Q484.Scales Q484.Height Q484.FourierCut Q484.Upper Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {I J : Type} {d N : ℕ} [NeZero N]

def curveBoxChartPerm (h : Fin d ≃ Col I J) (u : CoordinateAut (Col I J) N) :
    Equiv.Perm (Fin d → ZMod N) :=
  ((curveBoxGridEquiv h N).trans u.toEquiv).trans (curveBoxGridEquiv h N).symm

def curveBoxChartPreimage (h : Fin d ≃ Col I J) (u : CoordinateAut (Col I J) N)
    (chart : Finset (Fin d → ZMod N)) : Finset (Fin d → ZMod N) :=
  chart.map (curveBoxChartPerm h u).symm.toEmbedding

theorem curveBoxChartPreimage_card (h : Fin d ≃ Col I J) (u : CoordinateAut (Col I J) N)
    (chart : Finset (Fin d → ZMod N)) :
    (curveBoxChartPreimage h u chart).card = chart.card :=
  card_map (curveBoxChartPerm h u).symm.toEmbedding

theorem curveBoxChartPreimage_iff (h : Fin d ≃ Col I J) (u : CoordinateAut (Col I J) N)
    (chart : Finset (Fin d → ZMod N)) (x : Fin d → ZMod N) :
    x ∈ curveBoxChartPreimage h u chart ↔ (u (x ∘ h.symm)) ∘ h ∈ chart := by
  let p := curveBoxChartPerm h u
  change x ∈ chart.map p.symm.toEmbedding ↔ p x ∈ chart
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change p (p.symm y) ∈ chart
    rwa [p.apply_symm_apply]
  · intro hx
    exact mem_map.mpr ⟨p x,hx,p.symm_apply_apply x⟩

theorem curveBoxChartPreimage_register (h : Fin d ≃ Col I J) (u : CoordinateAut (Col I J) N)
    (chart : Finset (Fin d → ZMod N)) {R : Type} (x : (Fin d → ZMod N) × R) :
    x.1 ∈ curveBoxChartPreimage h u chart ↔
      (curveBoxRegister R (curveBoxGridEquiv h N) u x).1 ∈ chart :=
  curveBoxChartPreimage_iff h u chart x.1

variable [LinearOrder I] [Fintype I] (h : Fin d ≃ Col I (PairIndex I))

theorem curveBoxAuxChartRegister {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n], ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        (∀ x, x ∉ chart ↔ curveBoxAuxKeep h x) ∧
        ∀ u : CoordinateAut (Col I (PairIndex I)) n,
          (curveBoxChartPreimage h u chart).card * ⌊smoothR (m i)⌋₊ ^ 40 ≤
            Fintype.card (Fin d → ZMod n) ∧
          ∀ x, x ∉ curveBoxChartPreimage h u chart ↔
            curveBoxAuxKeep h ((u (x ∘ h.symm)) ∘ h) := by
  filter_upwards [curveBoxAuxChart h scale hk] with i run
  intro n hn
  obtain ⟨chart,hc,keep⟩ := run
  refine ⟨chart,hc,keep,fun u => ⟨?_,?_⟩⟩
  · rwa [curveBoxChartPreimage_card]
  · intro x
    rw [curveBoxChartPreimage_iff, keep]

theorem curveBoxJointChartRegister {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n] {E E₀ : Type} [AddCommGroup E] [AddCommGroup E₀]
        (b₀ : killedBy n E₀ ≃+ ZMod n × ZMod n) (b : killedBy n E ≃+ ZMod n × ZMod n)
        (q p : I → E) (u : CoordinateAut (Col I (PairIndex I)) n),
      ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x, x ∉ chart ↔ curveBoxPointKeep h b₀ b q p x ∧
          curveBoxAuxKeep h ((u (x ∘ h.symm)) ∘ h) := by
  let C := Fintype.card (CurveBoxBlock I)
  filter_upwards [chart_keep_scale scale hk (C * (2 * Fintype.card I + 1) + C * 1)]
    with i size
  intro n hn E E₀ _ _ b₀ b q p u
  obtain ⟨a,ha,ka⟩ := curveBoxChartBound h _ (curveBoxFailures_card b₀ b q p)
  obtain ⟨t,ht,kt⟩ := curveBoxChartBound (N := n) h (fun _ _ => {0}) (C := 1) (by simp)
  let cut := a ∪ curveBoxChartPreimage h u t
  have hc : cut.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) := by
    apply size
    apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
    rw [curveBoxChartPreimage_card,add_mul,add_mul]
    exact Nat.add_le_add ha ht
  refine ⟨univ.filter (fun x => ¬(curveBoxPointKeep h b₀ b q p x ∧
    curveBoxAuxKeep h ((u (x ∘ h.symm)) ∘ h))), ?_, by simp⟩
  apply le_trans _ hc
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  by_contra hx'
  have aa : x ∉ a := fun hxa => hx' (mem_union.mpr (.inl hxa))
  have tt : (u (x ∘ h.symm)) ∘ h ∉ t := fun hxt =>
    hx' (mem_union.mpr (.inr ((curveBoxChartPreimage_iff h u t x).mpr hxt)))
  exact (mem_filter.mp hx).2 ⟨(curveBoxPointKeep_iff h b₀ b q p x).mpr (ka x aa),
    fun j hj => kt _ tt j (mem_singleton.mpr hj)⟩

end
end Q484.JointCrystal
