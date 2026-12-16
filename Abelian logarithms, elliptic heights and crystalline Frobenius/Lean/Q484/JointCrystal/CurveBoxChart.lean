import Q484.Crystal.Columns
import Q484.FourierCut.ChartKeepScale

namespace Q484.JointCrystal
open Q484.Crystal Q484.Scales Q484.FourierCut Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

abbrev CurveBoxBlock (I : Type) := I ⊕ Fin 2 ⊕ Fin 2

variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J)

def curveBoxColumn (b : CurveBoxBlock I) (a : Fin 2) : Col I J :=
  match b with
  | .inl i => .log i a
  | .inr (.inl j) => .moving a j
  | .inr (.inr j) => .fixed a j

def curveBoxPair (b : CurveBoxBlock I) (x : Fin d → ZMod N) : Fin 2 → ZMod N :=
  fun i => x (h.symm (curveBoxColumn b i))

private def chartShift (b : CurveBoxBlock I) (v : Fin 2 → ZMod N) (i : Fin d) : ZMod N :=
  match b, h i with
  | .inl j, .log l a => if l = j then v a else 0
  | .inr (.inl j), .moving a l => if l = j then v a else 0
  | .inr (.inr j), .fixed a l => if l = j then v a else 0
  | _, _ => 0

private theorem chartShift_scalar (b : CurveBoxBlock I) (v : Fin 2 → ZMod N) :
    chartShift h b v (h.symm .scalar) = 0 := by
  rcases b with i | (i | i) <;> simp [chartShift]

private theorem chartShift_pair (b : CurveBoxBlock I) (x : Fin d → ZMod N)
    (v : Fin 2 → ZMod N) :
    curveBoxPair h b (x + chartShift h b v) = curveBoxPair h b x + v := by
  funext a
  rcases b with i | (i | i) <;> simp [curveBoxPair, chartShift, curveBoxColumn]

theorem curveBoxSlice (b : CurveBoxBlock I)
    (bad : ZMod N → Finset (Fin 2 → ZMod N)) {C : ℕ} (hb : ∀ a, (bad a).card ≤ C) :
    (univ.filter (fun x : Fin d → ZMod N =>
      curveBoxPair h b x ∈ bad (x (h.symm .scalar)))).card * N^2 ≤
        C * Nat.card (Fin d → ZMod N) := by
  let f := fun x : Fin d → ZMod N =>
    if curveBoxPair h b x ∈ bad (x (h.symm .scalar)) then (1 : ℕ) else 0
  have point (x : Fin d → ZMod N) :
      (∑ v : Fin 2 → ZMod N, f (x + chartShift h b v)) ≤ C := by
    simp only [f, chartShift_pair, Pi.add_apply, chartShift_scalar, add_zero]
    refine (Equiv.sum_comp (Equiv.addLeft (curveBoxPair h b x))
      (fun v => if v ∈ bad (x (h.symm .scalar)) then (1 : ℕ) else 0)).le.trans ?_
    simpa using hb (x (h.symm .scalar))
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_comm] at total
  have hx (v : Fin 2 → ZMod N) :
      (∑ x, f (x + chartShift h b v)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (chartShift h b v)) f
  simp only [hx, sum_const, card_univ, smul_eq_mul, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at total
  rw [card_filter, Nat.card_eq_fintype_card, mul_comm, mul_comm C]
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using total

variable [Fintype I]

def curveBoxChartKeep (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    (x : Fin d → ZMod N) : Prop :=
  ∀ b, curveBoxPair h b x ∉ bad b (x (h.symm .scalar))

theorem curveBoxChartBound (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    {C : ℕ} (hb : ∀ b a, (bad b a).card ≤ C) :
    ∃ chart : Finset (Fin d → ZMod N),
      chart.card * N^2 ≤ (Fintype.card (CurveBoxBlock I) * C) * Nat.card (Fin d → ZMod N) ∧
      ∀ x ∉ chart, curveBoxChartKeep h bad x := by
  let cut := fun b => univ.filter (fun x : Fin d → ZMod N =>
    curveBoxPair h b x ∈ bad b (x (h.symm .scalar)))
  refine ⟨univ.biUnion cut, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    have hs := sum_le_sum (s := univ) (fun b _ => curveBoxSlice h b (bad b) (hb b))
    simpa only [sum_const, card_univ, smul_eq_mul, mul_assoc] using hs
  · intro x hx b hm
    exact hx (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)

theorem curveBoxChart {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n] (bad : CurveBoxBlock I → ZMod n → Finset (Fin 2 → ZMod n)),
      (∀ b a, (bad b a).card ≤ C) →
      ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x ∉ chart, curveBoxChartKeep h bad x := by
  filter_upwards [chart_keep_scale scale hk (Fintype.card (CurveBoxBlock I) * C)] with i size
  intro n hn bad hb
  obtain ⟨chart,hc,hk'⟩ := curveBoxChartBound h bad hb
  exact ⟨chart,size chart hc,hk'⟩

theorem curveBoxChartPoles {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ i in atTop,
      let n := m i ^ k
      ∀ [NeZero n] {Y : Type} (point : CurveBoxBlock I → ZMod n → (Fin 2 → ZMod n) → Y)
        (pole : CurveBoxBlock I → Finset Y),
      (∀ b a, Function.Injective (point b a)) → (∀ b, (pole b).card ≤ C) →
      ∃ chart : Finset (Fin d → ZMod n),
        chart.card * ⌊smoothR (m i)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod n) ∧
        ∀ x ∉ chart, ∀ b, point b (x (h.symm .scalar)) (curveBoxPair h b x) ∉ pole b := by
  filter_upwards [curveBoxChart h scale hk C] with i run
  intro n hn Y point pole hi hp
  let bad := fun b a => univ.filter (fun v => point b a v ∈ pole b)
  have hb (b a) : (bad b a).card ≤ C := by
    refine le_trans ?_ (hp b)
    exact card_le_card_of_injOn (point b a) (fun _ hv => (mem_filter.mp hv).2) (hi b a).injOn
  obtain ⟨chart,hc,keep⟩ := run bad hb
  exact ⟨chart,hc,fun x hx b hm => keep x hx b (mem_filter.mpr ⟨mem_univ _,hm⟩)⟩

end
end Q484.JointCrystal
