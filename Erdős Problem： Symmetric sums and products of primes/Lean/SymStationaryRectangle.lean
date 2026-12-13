import SymStationaryWeak
import SymStationaryBox
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime
theorem rectangle_sieve (hs : FiniteSieve) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ))
    (r : ℕ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin r → ℝ, (∀ i, a i < b i) →
    (∑' n : {f : Fin r → ℕ // StrictMono f ∧ ∀ i, 0 < f i},
      (μ : Measure Ω) {ω | ∀ i, ω (n.val i) ∈ Set.Ioo (a i) (b i)}) ≤
      ENNReal.ofReal (K * ∏ i, (b i - a i)) := by
  obtain ⟨C,hC,bnd⟩ := hs r hr
  refine ⟨C * 2^r, by positivity, ?_⟩
  intro a b h
  obtain ⟨t,ht,S,hS,cov⟩ := box_cover a b h
  let U (x : Fin r → ℝ) (f : Fin r → ℕ) := {ω : Ω | ∀ i, |ω (f i)-x i| < t}
  have op (x : Fin r → ℝ) (f : Fin r → ℕ) : IsOpen (U x f) := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have bound (x : Fin r → ℝ) :
      ∑ n ∈ F, (μ : Measure Ω) (U x n.val) ≤ ENNReal.ofReal (C * t^r) := by
    have b' := finite_weak_bound hφ hμ (F.image Subtype.val) (U x) (op x) (C:=C*t^r) (by
      have k := bnd x t ht (F.image Subtype.val) (by
        intro f hf
        obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hf
        exact n.property)
      filter_upwards [k] with N hN
      rw [← mul_assoc]
      apply le_trans _ hN
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact hn)
    rw [Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)] at b'
    have e := ENNReal.ofReal_le_ofReal b'
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at e
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using e
  calc
    _ ≤ ∑ n ∈ F, ∑ x ∈ S, (μ : Measure Ω) (U x n.val) := by
      apply Finset.sum_le_sum
      intro n hn
      apply le_trans _ (measure_biUnion_finset_le S (fun x => U x n.val))
      apply measure_mono
      intro ω hω
      obtain ⟨x,hx,hit⟩ := cov (fun i => ω (n.val i)) hω
      exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,hit⟩⟩
    _ ≤ ∑ _x ∈ S, ENNReal.ofReal (C*t^r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun x _ => bound x)
    _ = ENNReal.ofReal (C * (S.card*t^r)) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm, ENNReal.ofReal_mul (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      rw [mul_assoc C]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS hC.le)
#print axioms rectangle_sieve
end SymPrime
