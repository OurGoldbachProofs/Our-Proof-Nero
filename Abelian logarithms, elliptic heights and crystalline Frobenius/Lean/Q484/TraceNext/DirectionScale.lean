import Q484.TraceNext.Direction
import Q484.Upper.FrequencyPackage
import Q484.ExtensionsFull.SharpCoordinates

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Filter
open scoped Classical

private theorem direction_loss {m : ℕ} (hm : 6 ≤ m) :
    3 * (2 : ℝ)^(-(m : ℝ)^4/2) ≤ (2 : ℝ)^(-2*(m : ℝ)^3) ∧
    3 * (2 : ℝ)^(-(m : ℝ)^4) ≤ 1 := by
  have hm' : 6 ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : 2 ≤ (m : ℝ)^3 :=
    le_trans (by norm_num : (2 : ℝ) ≤ 6^3) (pow_le_pow_left₀ (by norm_num) hm' _)
  have h4 : 6 * (m : ℝ)^3 ≤ (m : ℝ)^4 := by
    rw [pow_succ' (m : ℝ) 3]
    exact mul_le_mul_of_nonneg_right hm' (by positivity)
  have h : (3 : ℝ) ≤ (2 : ℝ)^(2 : ℝ) := by norm_num
  constructor
  · refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h3,h4])
  · refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [h3,h4])

set_option maxHeartbeats 2300000 in
/-- The constants are uniform over all lattices and boxes of fixed
dimension and polynomial side lengths. The same v separates all pairs. -/
theorem directionParameters {m D : ℕ → ℕ} (scale : PaperScale m D) (k c : ℕ) :
    ∀ᶠ r in atTop, ∀ {ι : Type} [Fintype ι] {w N d : ℕ} [NeZero N]
      {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
      (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
      (x : EuclideanSpace ℂ ι) (δ : ℝ)
      (q : Fin w → ℕ) [∀ i, NeZero (N*q i)] (a : Fin w),
      N = m r ^ k → w ≤ c → tileRows d (∏ j, q j) ≤ m r ^ c →
      (∀ i, q i ≤ m r ^ c) →
      (∀ i j, A i j = (basis j).val i) → B * A = 1 →
      (∀ j, ‖(basis j).val‖ ≤ (m r : ℝ)) →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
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
  filter_upwards [scale.m_top.eventually (latticeFrequencySize k c),
    scale.m_top.eventually (eventually_ge_atTop 6),
    scale.m_top.eventually (eventually_ge_atTop c), target_coeff_scale scale c 0]
    with r size hm hc hfac
  intro ι _ w N d _ W basis A B x δ q _ a hN hw ht hq hA hBA hv hdist hx
  obtain ⟨u,hu,hu'⟩ := sharp_bounded_coordinates basis A B hA hBA hv x hdist hx (hfac.2 w hw)
  obtain ⟨M,hwidth,hcard,hM,_⟩ := size hN hw q a ht hq
  have ha : ∀ i j, ‖(A i j : ℂ)‖ ≤ 2^((m r)^2) := by
    intro i j
    rw [hA, Complex.norm_intCast]
    have hh := (norm_le_pi_norm (basis j).val i).trans (hv j)
    rw [Int.norm_eq_abs] at hh
    have h2 : m r ≤ (m r)^2 := by nlinarith
    exact hh.trans (by exact_mod_cast h2.trans (Nat.lt_two_pow_self (n := (m r)^2)).le)
  let ε := (2 : ℝ)^(-(m r : ℝ)^4)
  let tol := (2 : ℝ)^(-(m r : ℝ)^4/2)
  have hm4 : 4 ≤ m r := by omega
  have hh := direction_loss hm
  have hlimit := latticeFrequencyLimit (full := (Finset.univ : Finset Unit))
    (u := fun _ => u) (ε := ε) hm4 (hw.trans hc) (fun _ => hu)
    hM hcard hwidth hh.2 ⟨(), Finset.mem_univ _⟩
  have hcost := latticeFrequencyCost A u (fun i => ∑ j, (A i j : ℂ)*u j)
    (C := (gridFrequencySet N d q a).card) (M := M) (ε := ε/3) (δ := tol)
    hm4 (by exact_mod_cast hcard) (by exact_mod_cast hM) (hw.trans hc) ha
    (by unfold ε; ring) le_rfl (fun _ => by rw [sub_self,norm_zero]; unfold tol; positivity)
  refine ⟨u,M,hwidth,hlimit,?_⟩
  intro i
  have hf := hcost i
  rw [sub_self, norm_zero, zero_add] at hf
  refine add_le_add (hu' i) ?_
  have hl : 3 * tol ≤ (2 : ℝ)^(-2*(m r : ℝ)^3) := hh.1
  linarith only [hf,hl]

set_option maxHeartbeats 2300000 in
/-- The constants are uniform over all lattices and boxes of fixed
dimension and polynomial side lengths. The same v separates all pairs. -/
theorem directionScale {m D : ℕ → ℕ} (scale : PaperScale m D) (k c : ℕ) :
    ∀ᶠ r in atTop, ∀ {ι : Type} [Fintype ι] {w N d : ℕ} [NeZero N]
      {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
      (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
      (x : EuclideanSpace ℂ ι) (δ : ℝ)
      (q : Fin w → ℕ) [∀ i, NeZero (N*q i)] (a : Fin w),
      N = m r ^ k → w ≤ c → tileRows d (∏ j, q j) ≤ m r ^ c →
      (∀ i, q i ≤ m r ^ c) →
      (∀ i j, A i j = (basis j).val i) → B * A = 1 →
      (∀ j, ‖(basis j).val‖ ≤ (m r : ℝ)) →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      ∃ v : Fin w → ℂ,
        (∀ y ∈ gridFrequencySet N d q a, ∀ z ∈ gridFrequencySet N d q a,
          y ≠ z → (2 : ℝ)^(-(m r : ℝ)^4) ≤ ‖tangentPairing v y - tangentPairing v z‖) ∧
        (∀ y ∈ gridFrequencySet N d q a, ‖tangentPairing v y‖ ≤ (2 : ℝ)^((m r)^4)) ∧
        ∀ i, ‖x i - ∑ j, (A i j : ℂ)*v j‖ ≤ δ + (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [directionParameters scale k c] with r h
  intro ι _ w N d _ W basis A B x δ q _ a hN hw ht hq hA hBA hv hdist hx
  obtain ⟨u,M,hwidth,hlimit,hcost⟩ := h basis A B x δ q a hN hw ht hq hA hBA hv hdist hx
  obtain ⟨v,_,hs,hb,he⟩ := commonDirection q a u M hwidth
    ((2 : ℝ)^(-(m r : ℝ)^4)) (by positivity) ((2 : ℝ)^((m r)^4)) hlimit
    A (fun i => x i) (δ + (2 : ℝ)^(-2*(m r : ℝ)^3)) hcost
  exact ⟨v,hs,hb,he⟩

end Q484.TraceNext
