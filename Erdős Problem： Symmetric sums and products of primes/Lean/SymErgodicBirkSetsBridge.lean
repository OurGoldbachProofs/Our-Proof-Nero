import SymBase

open Filter MeasureTheory
open scoped Topology Classical

namespace SymPrime

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

noncomputable def ncount (T : ℤ → X → X) (s : Set X) (f : ℕ → ℤ) (x : X) (n : ℕ) :=
  (Finset.range n).filter fun j => T (f j) x ∈ s

def freq (μ : Measure X) (T : ℤ → X → X) (s : Set X) (f : ℕ → ℤ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
    (ncount T s f x n).card / (n : ℝ))
      atTop (𝓝 (μ.real s))

theorem visit_bound {T : ℤ → X → X} {G : Set X}
    (hμ : μ.real Gᶜ < 1/1000)
    (pos : freq μ T Gᶜ (fun n => n))
    (neg : freq μ T Gᶜ (fun n => -(n : ℤ))) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℕ in atTop,
      ((Finset.Icc (-(3*(r:ℤ))) (3*(r:ℤ))).filter (fun z => T z x ∉ G)).card ≤ r/60 := by
  filter_upwards [pos, neg] with x hx hy
  have hl : Tendsto (fun r : ℕ => 3*r+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have bound : μ.real Gᶜ < 1 / 500 := by linarith
  filter_upwards [hl.eventually (hx.eventually (gt_mem_nhds bound)),
    hl.eventually (hy.eventually (gt_mem_nhds bound)), eventually_ge_atTop 10] with r hp hn hr
  let P := ncount T Gᶜ (fun n => n) x (3*r+1)
  let N := ncount T Gᶜ (fun n => -(n:ℤ)) x (3*r+1)
  have aux (a : ℕ) (ha : (a : ℝ) / ((3*r+1 : ℕ) : ℝ) < 1/500) :
      500 * a < 3*r+1 := by
    have hb := (div_lt_iff₀ (by positivity : (0:ℝ) < ((3*r+1 : ℕ) : ℝ))).mp ha
    have hc : (500 : ℝ) * a < ((3*r+1 : ℕ) : ℝ) := by linarith
    exact_mod_cast hc
  have bp := aux _ hp
  have bn := aux _ hn
  have le : ((Finset.Icc (-(3*(r:ℤ))) (3*(r:ℤ))).filter (fun z => T z x ∉ G)).card ≤
      P.card + N.card := by
    refine le_trans (Finset.card_le_card (t := P.image (fun i : ℕ => (i : ℤ)) ∪ N.image (fun i : ℕ => -(i : ℤ))) ?_)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    simp only [Finset.mem_union, Finset.mem_image, P, N, ncount, Finset.mem_filter]
    obtain ⟨⟨hai,hbi⟩,hc⟩ := hi
    by_cases h : 0 ≤ i
    · exact Or.inl ⟨i.toNat,⟨by apply Finset.mem_range.mpr; omega,by rw [Int.toNat_of_nonneg h]; exact hc⟩,by omega⟩
    · have e : -((-i).toNat : ℤ) = i := by omega
      exact Or.inr ⟨(-i).toNat,⟨by apply Finset.mem_range.mpr; omega,by rw [e]; exact hc⟩,e⟩
  unfold P N at le
  omega

theorem visits_of_freq {T : ℤ → X → X} {E : Set X} {f : ℕ → ℤ}
    (he : 0 < μ.real E) (pos : freq μ T E f) :
    ∀ᵐ x ∂μ, ∀ C : ℕ, ∃ j : ℕ, C ≤ j ∧ T (f j) x ∈ E := by
  filter_upwards [pos] with x hx C
  by_contra! h
  have lim : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply he.not_ge
  apply le_of_tendsto_of_tendsto hx lim
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : ((Finset.range n).filter fun j => T (f j) x ∈ E) ⊆ Finset.range C :=
    fun j hj => Finset.mem_range.mpr (lt_of_not_ge fun hj' => h j hj' (Finset.mem_filter.mp hj).2)
  have le := Finset.card_le_card sub
  rw [Finset.card_range] at le
  exact_mod_cast le
end SymPrime

open Filter MeasureTheory
open scoped Topology Classical
namespace SymPrime
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem shift_comp_birk (i j : ℤ) (x : Ω) :
    shift i (shift j x) = shift (i+j) x := by
  funext k
  simp only [shift, add_assoc, zero_add]
  ring

private theorem shift_zero_birk (x : Ω) : shift 0 x = x := by
  funext k
  simp [shift]

theorem shift_iter_birk (a : ℤ) (i : ℕ) (x : Ω) :
    (shift a)^[i] x = shift ((i : ℤ) * a) x := by
  induction i with
  | zero => simp [shift_zero_birk]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,shift_comp_birk]
    congr 2
    push_cast
    ring

theorem shift_neg_ergodic (h : Ergodic (shift 1) μ) : Ergodic (shift (-1)) μ := by
  let e : Ω ≃ᵐ Ω := {
    toFun := shift 1, invFun := shift (-1)
    left_inv := fun x => by rw [shift_comp_birk]; norm_num [shift_zero_birk]
    right_inv := fun x => by rw [shift_comp_birk]; norm_num [shift_zero_birk]
    measurable_toFun := by change Measurable (shift 1); unfold shift; fun_prop
    measurable_invFun := by change Measurable (shift (-1)); unfold shift; fun_prop }
  have he : Ergodic e μ := h
  exact he.symm

def TimeAverage (μ : Measure Ω) (a : ℤ) (s : Set Ω) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      s.indicator (fun _ => (1 : ℝ)) ((shift a)^[i] x)) / (n:ℝ))
        atTop (𝓝 (μ.real s))

theorem single_freq {a : ℤ} {s : Set Ω} (ha : TimeAverage μ a s) :
    freq μ shift s (fun i => (i:ℤ) * a) := by
  filter_upwards [ha] with x hx
  simpa [ncount,shift_iter_birk, Set.indicator, Finset.sum_boole] using hx

end SymPrime
