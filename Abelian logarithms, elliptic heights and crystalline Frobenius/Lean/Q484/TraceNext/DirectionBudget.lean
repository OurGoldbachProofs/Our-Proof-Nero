import Q484.TraceNext.DirectionEuclidean
import Q484.TraceNext.TileEstimate
import Q484.Criterion.ColumnRange
import Q484.Stopping.TargetTile

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 3000000 in
/-- The lattice budget gives both the common separated direction and
the unperturbed input required by localBoxes, with the same grid. -/
theorem directionBudget {m D : ℕ → ℕ} (scale : PaperScale m D) (k b : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, ∀ {ι : Type} [Fintype ι] {w N : ℕ} [NeZero N]
      {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
      (S : AddSubgroup (ι → ZMod N)) (A : Matrix ι (Fin w) ℤ)
      (enum : Fin b ≃ ι) (x : EuclideanSpace ℂ ι) (δ t : ℝ) (a : Fin w),
      N = m r ^ k → w ≤ b → S.index = m r → 0 ≤ t →
      (∀ i j, A i j = (basis j).val i) →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      let d := (S ⊔ (ColumnMap N A).range).index
      let X := fun j i => A (enum i) j
      (D r:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (d:ℝ) →
      let q := sideMultiplier (fun j => ‖X j‖) (D r) t η
      (∀ i, 0 < q i) ∧
      (∃ v : Fin w → ℂ,
        (∀ y ∈ gridFrequencySet N d q a, ∀ z ∈ gridFrequencySet N d q a,
          y ≠ z → (2 : ℝ)^(-(m r : ℝ)^4) ≤ ‖tangentPairing v y - tangentPairing v z‖) ∧
        (∀ y ∈ gridFrequencySet N d q a, ‖tangentPairing v y‖ ≤ (2 : ℝ)^((m r)^4)) ∧
        ‖x - WithLp.toLp 2 (fun i => ∑ j, (A i j : ℂ)*v j)‖ ≤
          δ + Real.sqrt (Fintype.card ι) * (2 : ℝ)^(-2*(m r : ℝ)^3)) ∧
      let ε := (2 : ℝ)^(-(m r : ℝ)^4)
      ∃ (u : Fin w → ℂ) (M : ℕ),
        (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
        (∀ y ∈ gridFrequencySet N d q a,
          ‖tangentPairing u y‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(y i : ℂ)‖ ≤
            (2:ℝ)^((m r)^4)) ∧
        ∀ i, ‖x i - ∑ j, (A i j : ℂ)*u j‖ +
          ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) *
            (2*(M : ℝ)+1)^Fintype.card (Fin w) * ∑ j, ‖(A i j : ℂ)‖ ≤
              δ + (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [uniformTileBoundary scale b hη 0 0,
    scale.D_top.eventually (eventually_ge_atTop 1),
    directionEuclidean scale k (b+1), directionParameters scale k (b+1)]
    with r boundary hD euclid params
  intro ι _ w N _ W basis S A enum x δ t a hN hw hi ht hA hdist hx d X budget q
  have hn : ∀ j, X j ≠ 0 := by
    intro j hj
    apply basis.ne_zero j
    apply Subtype.ext
    funext i
    obtain ⟨i,rfl⟩ := enum.surjective i
    change (basis j).val (enum i) = 0
    rw [← hA]
    exact congrFun hj i
  have hd : 0 < d := AddSubgroup.index_pos
  have hm : d ≤ m r := target_sup_index_le S _ hi
  have hv (j : Fin w) : ‖(basis j).val‖ ≤ (m r : ℝ) := by
    have hnorm := side_norm_le (v := fun l => ‖X l‖)
      (fun l => integral_side_norm_ge_one _ (hn l))
      (by exact_mod_cast hD : 1 ≤ (D r:ℝ)) ht hη.le budget
      (Nat.cast_le.mpr hm : (d:ℝ) ≤ m r) j
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (m r) : (0:ℝ) ≤ m r)).mpr
    intro i
    obtain ⟨i,rfl⟩ := enum.surjective i
    rw [← hA]
    exact (norm_le_pi_norm (X j) i).trans hnorm
  obtain ⟨hp,hc⟩ := boundary w (Nat.zero_lt_of_lt a.isLt) hw X d N t
    (fun _ => 0) hn hd (NeZero.pos N) ht budget (by
      intro j
      simp only [Int.natAbs_zero,Nat.cast_zero,Real.rpow_zero,mul_one]
      positivity)
  rw [Real.rpow_zero] at hc
  obtain ⟨hprod,hrows,_⟩ := tileEstimate q (fun _ => 0) hd hm hp
    (W := 1) le_rfl hc a
  have hpower : m r ≤ m r ^ (b+1) := Nat.le_self_pow (by omega) _
  have hq (i : Fin w) : q i ≤ m r ^ (b+1) := by
    have hle : q i ≤ ∏ j, q j :=
      Nat.le_of_dvd (Finset.prod_pos (fun j _ => hp j))
        (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    exact hle.trans (hprod.trans (hm.trans hpower))
  letI : ∀ i, NeZero (N*q i) := fun i => ⟨(Nat.mul_pos (NeZero.pos N) (hp i)).ne'⟩
  obtain ⟨B,hBA⟩ := directionLeftInverse basis A hA
  have hw' := hw.trans (Nat.le_succ b)
  refine ⟨hp, ?_, params basis A B x δ q a hN hw' (hrows.trans hpower) hq hA hBA hv hdist hx⟩
  obtain ⟨v,hs,hb,he⟩ := euclid basis x δ q a hN hw' (hrows.trans hpower) hq hv hdist hx
  exact ⟨v,hs,hb,by simpa only [hA] using he⟩

end Q484.TraceNext
