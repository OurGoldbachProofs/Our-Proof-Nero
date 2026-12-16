import Q484.TraceNext.DirectionScale
import Q484.MovingCompare.LatticeRetract
import Q484.Criterion.CorrectedFrob

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Filter
open scoped Classical

theorem directionLeftInverse {ι : Type} [Fintype ι] {w : ℕ}
    {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
    (A : Matrix ι (Fin w) ℤ) (hA : ∀ i j, A i j = (basis j).val i) :
    ∃ B : Matrix (Fin w) ι ℤ, B * A = 1 := by
  obtain ⟨r,hr⟩ := lattice_retract W
  refine ⟨Matrix.of fun j i => basis.repr (r (Pi.single i 1)) j, ?_⟩
  ext j k
  have h : ∑ i, A i k • (Pi.single i 1 : ι → ℤ) = (basis k).val := by
    funext t
    rw [Finset.sum_apply, Finset.sum_eq_single t]
    · simp [hA]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have hs := congrArg (fun x => basis.repr (r x) j) h
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, hr, Module.Basis.repr_self, Finsupp.single_apply] at hs
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [Matrix.of_apply, mul_comm, eq_comm] using hs

/- The small perturbation has Euclidean cost at most sqrt(dim) times
the coordinate loss. The projection error retains its original coefficient. -/
set_option maxHeartbeats 2000000 in
theorem directionEuclidean {m D : ℕ → ℕ} (scale : PaperScale m D) (k c : ℕ) :
    ∀ᶠ r in atTop, ∀ {ι : Type} [Fintype ι] {w N d : ℕ} [NeZero N]
      {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
      (x : EuclideanSpace ℂ ι) (δ : ℝ)
      (q : Fin w → ℕ) [∀ i, NeZero (N*q i)] (a : Fin w),
      N = m r ^ k → w ≤ c → tileRows d (∏ j, q j) ≤ m r ^ c →
      (∀ i, q i ≤ m r ^ c) → (∀ j, ‖(basis j).val‖ ≤ (m r : ℝ)) →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      ∃ v : Fin w → ℂ,
        (∀ y ∈ gridFrequencySet N d q a, ∀ z ∈ gridFrequencySet N d q a,
          y ≠ z → (2 : ℝ)^(-(m r : ℝ)^4) ≤ ‖tangentPairing v y - tangentPairing v z‖) ∧
        (∀ y ∈ gridFrequencySet N d q a, ‖tangentPairing v y‖ ≤ (2 : ℝ)^((m r)^4)) ∧
        ‖x - WithLp.toLp 2 (fun i => ∑ j, ((basis j).val i : ℂ)*v j)‖ ≤
          δ + Real.sqrt (Fintype.card ι) * (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [directionScale scale k c] with r h
  intro ι _ w N d _ W basis x δ q _ a hN hw ht hq hv hdist hx
  let A := Matrix.of fun i j => (basis j).val i
  obtain ⟨B,hBA⟩ := directionLeftInverse basis A (fun _ _ => rfl)
  obtain ⟨y,hy,he⟩ := (complexSpace W).isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, (complexSpace W).zero_mem⟩ x
  rw [he, dist_eq_norm] at hdist
  have hzero : Metric.infDist y (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ 0 := by
    exact (Metric.infDist_le_dist_of_mem hy).trans (dist_self y).le
  have hy' (i : ι) : ‖y i‖ + 0 ≤ (2 : ℝ)^(m r) := by
    rw [add_zero]
    have hb : ‖x i - y i‖ ≤ ‖x-y‖ := by
      change ‖(x-y) i‖ ≤ ‖x-y‖
      rw [EuclideanSpace.norm_eq]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun j => ‖(x-y) j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hn := norm_sub_le (x i) (x i - y i)
    rw [sub_sub_cancel] at hn
    exact hn.trans ((add_le_add le_rfl (hb.trans hdist)).trans (hx i))
  obtain ⟨v,hs,hb,hv'⟩ := h basis A B y 0 q a hN hw ht hq
    (fun _ _ => rfl) hBA hv hzero hy'
  refine ⟨v,hs,hb,(norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add hdist ?_)⟩
  apply corrected_frob_bound _ _ (by positivity)
  intro i
  simpa only [zero_add, A, Matrix.of_apply] using hv' i

end Q484.TraceNext


