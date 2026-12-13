import SymBase
import SymTransferMarks
import SymTransferTail
open MeasureTheory Filter SymPrime
open scoped Classical ENNReal
namespace SymTransfer
set_option maxHeartbeats 900000 in
theorem large {μ : Measure Ω} [IsProbabilityMeasure μ] (T : ℤ → Ω → Ω)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (σ : ℝ)
    (h : ∀ᵐ x ∂μ, ∃ m : ℕ, (∑' n : ℕ,
      if 0 < n ∧ 2*(m:ℝ) < σ*(x n + x (-↑n)) then (n:ℝ≥0∞)⁻¹ else 0) < ∞) :
    ∃ (m N : ℕ) (G : Set Ω), MeasurableSet G ∧ μ.real Gᶜ < 1/1000 ∧
      (∀ x ∈ G, ∀ r ≥ N, ((Finset.Icc 1 r).filter (fun n : ℕ =>
        0 < n ∧ 2*(m:ℝ) < σ*(x n + x (-↑n)))).card ≤ r / 100) ∧
      ∀ᵐ x ∂μ, ∀ᶠ r : ℕ in atTop, ((Finset.Icc 1 (3*r)).filter (fun n : ℕ =>
        T n x ∈ G ∩ {y : Ω | 0 < n ∧ 2*(m:ℝ) < σ*(y n + y (-↑n))} ∨
        T (-↑n) x ∈ G ∩ {y : Ω | 0 < n ∧ 2*(m:ℝ) < σ*(y n + y (-↑n))})).card ≤ 3*r/1000 := by
  let A (m n : ℕ) := {y : Ω | 0 < n ∧ 2*(m:ℝ) < σ*(y n + y (-↑n))}
  have ma (m n : ℕ) : MeasurableSet (A m n) := by
    unfold A
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))
  let f (m : ℕ) (x : Ω) := ∑' n : ℕ, if x ∈ A m n then (n:ℝ≥0∞)⁻¹ else 0
  have mf (m : ℕ) : Measurable (f m) := by
    unfold f
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s
      (fun i _ => measurable_const.ite (ma m i) measurable_const)
  have dec {i j : ℕ} (ij : i ≤ j) (x : Ω) : f j x ≤ f i x := by
    apply tsum_le_tsum
    intro n
    by_cases hx : x ∈ A j n
    · have hi : x ∈ A i n := ⟨hx.1,lt_of_le_of_lt (by gcongr) hx.2⟩
      simp [hx,hi]
    · simp [hx]
  let C (m : ℕ) := {x | f m x ≤ m}
  have mc (m : ℕ) : MeasurableSet (C m) := measurableSet_le (mf m) measurable_const
  have co : Monotone C := fun i j ij x hx =>
    (dec ij x).trans ((show f i x ≤ i from hx).trans (Nat.cast_le.mpr ij))
  have full : ∀ᵐ x ∂μ, ∃ m, x ∈ C m := by
    filter_upwards [h] with x hx
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (show f i x ≠ ∞ from hi.ne)
    exact ⟨max i j,(dec (le_max_left i j) x).trans (hj.le.trans (Nat.cast_le.mpr (le_max_right i j)))⟩
  let δ := ENNReal.ofReal (1/3000)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨m,sm⟩ := large_cover C mc co full pos
  let D (n : ℕ) := C m ∩ A m n
  have md (n : ℕ) : MeasurableSet (D n) := (mc m).inter (ma m n)
  have bd (B : Set Ω) (sub : B ⊆ C m) (x : Ω) :
      (∑' n : ℕ, if x ∈ B ∩ A m n then (n:ℝ≥0∞)⁻¹ else 0) ≤ m := by
    by_cases hx : x ∈ B
    · simpa only [Set.mem_inter_iff,hx,true_and] using (show f m x ≤ m from sub hx)
    · simp [hx]
  have fin := bd (C m) (Set.Subset.refl _)
  obtain ⟨N,W,mw,sw,count⟩ := freq_uniform μ D md 100 (by decide) δ pos
    (Eventually.of_forall fun x => by convert lt_of_le_of_lt (fin x) (ENNReal.natCast_lt_top m) using 1; congr 2; funext; congr 1)
  let G := C m ∩ W
  have mg : MeasurableSet G := (mc m).inter mw
  refine ⟨m,N,G,mg,?_,?_,?_⟩
  · have b : μ Gᶜ ≤ δ + δ := by
      unfold G
      rw [Set.compl_inter]
      exact (measure_union_le _ _).trans (add_le_add sm.le sw.le)
    unfold δ at b
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at b
    exact lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne b)
      (by rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num)
  · intro x hx r hr
    simpa only [D,Set.mem_inter_iff,hx.1,true_and,A,Set.mem_ofPred_eq] using count x hx.2 r hr
  · have hh := marks T hT (fun n => G ∩ A m n) (fun n => mg.inter (ma m n))
      (ENNReal.natCast_lt_top m) (fun x => by convert bd G Set.inter_subset_left x using 1; congr 2; funext; congr 1)
    filter_upwards [hh] with x hx
    have he := freq_eventually (fun n => {x | T n x ∈ G ∩ A m n ∨ T (-↑n) x ∈ G ∩ A m n})
      x 1000 (by decide) (by convert hx using 1; congr 2; funext; congr 1)
    obtain ⟨l,hl⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop l] with r hr
    convert hl (3*r) (by omega) using 1; congr 3
#print axioms large
end SymTransfer
