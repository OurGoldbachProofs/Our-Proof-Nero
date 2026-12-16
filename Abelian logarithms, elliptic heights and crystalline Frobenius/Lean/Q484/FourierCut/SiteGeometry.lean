import Q484.Arch.Axis
import Q484.Arch.Box
import Q484.Arch.Volume
import Q484.FourierCut.GridLift

namespace Q484.FourierCut
open Q484.Arch MeasureTheory
open scoped ENNReal
noncomputable section

variable {d p N D W R : ℕ} {δ η : ℝ}

def siteDomain (δ : ℝ) (pole : Fin p → Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {y | (∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) ∧ ∀ j, y ∉ pole j}

def siteTube (N : ℕ) (η : ℝ) (s : Set (Fin d → ℝ)) : Finset (Fin d → Fin N) := by
  classical
  exact Finset.univ.filter fun x => ∃ y ∈ s, dist (gridPoint x) y < 3 * η

def siteFaces (d N D : ℕ) : Finset (Fin d → Fin N) :=
  (boxBad Unit d (axisEdges N N D)).image Prod.snd

def siteBad (N D : ℕ) (η : ℝ) (pole : Fin p → Set (Fin d → ℝ)) :
    Finset (Fin d → Fin N) :=
  siteFaces d N D ∪ Finset.univ.biUnion (fun j => siteTube N η (pole j))

theorem siteFaces_card (hn : 0 < N) (hw : D * W ^ 40 ≤ N) :
    (siteFaces d N D).card * W ^ 40 ≤ 2 * d * Fintype.card (Fin d → Fin N) := by
  have h : (axisEdges N N D).card ≤ 2 * D := by
    simpa only [Nat.div_self hn, one_mul] using axisEdges_card hn le_rfl D
  have h' : (axisEdges N N D).card * W ^ 40 ≤ 2 * N := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hw
  unfold siteFaces
  refine (Nat.mul_le_mul_right _ Finset.card_image_le).trans ?_
  simpa only [Fintype.card_prod, Fintype.card_unit, one_mul] using
    boxBad_card Unit d (axisEdges N N D) h'

theorem siteBad_card (pole : Fin p → Set (Fin d → ℝ)) (hn : 0 < N)
    (hw : D * W ^ 40 ≤ N) (hscale : (2 * d + p) * R ^ 40 ≤ W ^ 40)
    (hd : 0 < d) (ht : ∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤
      Fintype.card (Fin d → Fin N)) :
    (siteBad N D η pole).card * R ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  let T := fun j => siteTube N η (pole j)
  let n := Fintype.card (Fin d → Fin N)
  have ht' : (Finset.univ.biUnion T).card * W ^ 40 ≤ p * n := by
    calc
      _ ≤ (∑ j : Fin p, (T j).card) * W ^ 40 :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ j : Fin p, (T j).card * W ^ 40 := Finset.sum_mul _ _ _
      _ ≤ ∑ _j : Fin p, n := Finset.sum_le_sum fun j _ => ht j
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * d + p by omega)
  calc
    _ = (siteBad N D η pole).card * ((2 * d + p) * R ^ 40) := by ring
    _ ≤ (siteBad N D η pole).card * W ^ 40 := Nat.mul_le_mul_left _ hscale
    _ ≤ ((siteFaces d N D).card + (Finset.univ.biUnion T).card) * W ^ 40 :=
      Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
    _ ≤ (2 * d + p) * n := by
      rw [Nat.add_mul, Nat.add_mul (2 * d) p]
      exact Nat.add_le_add (siteFaces_card hn hw) ht'

theorem siteFaces_inside (hn : 0 < N) (hwidth : (δ + 3 * η) * N ≤ D)
    {x : Fin d → Fin N} (hx : x ∉ siteFaces d N D) (i : Fin d) :
    δ + 3 * η ≤ gridPoint x i ∧ gridPoint x i ≤ 1 - (δ + 3 * η) := by
  have he : x i ∉ axisEdges N N D := by
    intro hi
    exact hx (Finset.mem_image.mpr ⟨((), x), (mem_boxBad Unit d _).mpr ⟨i, hi⟩, rfl⟩)
  have hi : axisIndex N (x i) = 0 := by simp [axisIndex, Nat.div_self hn]
  simp only [axisEdges, Finset.mem_filter, Finset.mem_univ, true_and, hi, zero_mul,
    zero_add, axisEnd, Nat.div_self hn, lt_self_iff_false, ite_false] at he
  have hl : (D : ℝ) ≤ (x i).val := by exact_mod_cast (show D ≤ (x i).val by omega)
  have hh : ((x i).val : ℝ) + D < N := by
    exact_mod_cast (show (x i).val + D < N by omega)
  have hn' : 0 < (N : ℝ) := by positivity
  unfold gridPoint
  refine ⟨(le_div_iff₀ hn').mpr (hwidth.trans hl), (div_le_iff₀ hn').mpr ?_⟩
  linarith

theorem site_geometry (pole : Fin p → Set (Fin d → ℝ)) (hd : 0 < d) (hn : 0 < N)
    (hδ : 0 < δ) (hwidth : (δ + 3 * η) * N ≤ D)
    (hw : D * W ^ 40 ≤ N) (hscale : (2 * d + p) * R ^ 40 ≤ W ^ 40)
    (ht : ∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    (siteBad N D η pole).card * R ^ 40 ≤ Fintype.card (Fin d → Fin N) ∧
    (∀ x ∉ siteBad N D η pole, 3 * η ≤ Metric.infDist (gridPoint x) (siteDomain δ pole)ᶜ) ∧
    (∀ y ∈ siteDomain δ pole, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) := by
  classical
  refine ⟨siteBad_card pole hn hw hscale hd ht, ?_, fun _ hy => hy.1⟩
  intro x hx
  have hne : ((siteDomain δ pole)ᶜ).Nonempty := by
    refine ⟨0, ?_⟩
    intro h
    exact hδ.not_ge (h.1 ⟨0, hd⟩).1
  apply (Metric.le_infDist hne).mpr
  intro y hy
  by_contra! h
  apply hy
  constructor
  · intro i
    have hf : x ∉ siteFaces d N D := fun h' => hx (Finset.mem_union_left _ h')
    obtain ⟨hl, hu⟩ := siteFaces_inside hn hwidth hf i
    have he := (dist_le_pi_dist (gridPoint x) y i).trans h.le
    rw [Real.dist_eq, abs_le] at he
    constructor <;> linarith
  · intro j hj
    apply hx
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    unfold siteTube
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hj, h⟩

private theorem site_count_of_volume {m n : ℕ} {v b : ℝ≥0∞}
    (hv : v ≠ 0) (hfin : v ≠ ⊤)
    (h : (m : ℝ≥0∞) * v ≤ b)
    (hbudget : b * (W : ℝ≥0∞) ^ 40 ≤ (n : ℝ≥0∞) * v) :
    m * W ^ 40 ≤ n := by
  have hh : ((m * W ^ 40 : ℕ) : ℝ≥0∞) * v ≤ (n : ℝ≥0∞) * v := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h (show 0 ≤ (W : ℝ≥0∞) ^ 40 from bot_le)).trans hbudget
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at h'
  exact_mod_cast (le_of_mul_le_mul_right h' (ENNReal.toReal_pos hv hfin))

/-- A chart for one tube may have its own base, mesh, preparation order and radius.
The cover condition transports the real grid neighbourhood into this chart. -/
theorem siteTube_prepared {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (pole : Set (Fin d → ℝ)) (μ : Measure X)
    (cell : (Fin d → Fin N) → Set (X × ℂ)) (grid : (Fin d → Fin N) → X × ℂ)
    (hm : ∀ i, MeasurableSet (cell i))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (v : ℝ≥0∞) (hv : v ≠ 0) (hfin : v ≠ ⊤) (hvol : ∀ i, v ≤ (μ.prod volume) (cell i))
    (f : X × ℂ → ℝ) (hf : Measurable f) (L ρ ε τ : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (hcell : ∀ i x, x ∈ cell i → dist x (grid i) ≤ ρ)
    (hcover : ∀ i : Fin d → Fin N, ∀ y ∈ pole, dist (gridPoint i) y < 3 * η →
      ∃ z, dist (grid i) z ≤ ε ∧ f z ≤ τ)
    {u : ℕ} {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hτ : τ + L * (ρ + ε) < c * r ^ u)
    (h : ∀ x : X, ∃ root : Fin u → ℂ, ∀ z : ℂ,
      f (x,z) ≤ τ + L * (ρ + ε) → c * (∏ i, ‖z - root i‖) ≤ f (x,z))
    (hbudget : (u : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * NNReal.pi) * μ Set.univ *
      (W : ℝ≥0∞) ^ 40 ≤ (Fintype.card (Fin d → Fin N) : ℝ≥0∞) * v) :
    (siteTube N η pole).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  classical
  refine site_count_of_volume hv hfin ?_ hbudget
  refine prepared_tube_count μ cell grid hm hd v hvol f hf L ρ ε τ hL hlip hcell
    (siteTube N η pole) ?_ hc hr hτ h
  intro i hi
  unfold siteTube at hi
  obtain ⟨y, hy, hdist⟩ := (Finset.mem_filter.mp hi).2
  exact hcover i y hy hdist

end
end Q484.FourierCut
