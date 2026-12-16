import Q484.Quant.DiscEmbeddingScale
import Q484.Criterion.SingleEmbedding
import Q484.Smooth.SliceDimension
import Q484.Scales.CriterionBudget

namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Tensor
open Q484.Scales Filter Finset
open scoped Classical

theorem disc_station_degree {m d : ℕ → ℕ} (h : PaperScale m d)
    (k e : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ f : ℕ, (f : ℝ) ≤ C * ((m n ^ k : ℕ) : ℝ)^e →
      f ≤ (m n)^(k * e + 1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp h.m_top).eventually
    (eventually_ge_atTop C)] with n hn
  intro f hf
  have ht : (f : ℝ) ≤ (m n : ℝ) * ((m n ^ k : ℕ) : ℝ)^e :=
    hf.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [pow_succ', pow_mul]
  exact_mod_cast ht

theorem disc_station_width (height rows sizeN window : ℕ) :
    Fintype.card (sliceData height rows sizeN window) ≤ height * sizeN ^ rows := by
  simp only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)

set_option maxHeartbeats 1800000 in
theorem disc_embedding_station {m d : ℕ → ℕ} (h : PaperScale m d)
    {k : ℕ} (hk : 0 < k) (A e : ℕ) {a c B : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hB : c + 3 ≤ B) :
    ∀ᶠ n in atTop, ∀ (P : ℝ) (copies : ℕ), precision a (m n) (d n) ≤ P →
      copies ≤ (auxU k (m n))^A →
      let R := smoothR (m n)
      let W := precision a (m n) (d n) * R^c
      let U := auxU k (m n)
      ∀ {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]
        [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
        [DecidablePred (pairedProlongation (F := F) G)]
        {Z : Type*} [NormedAddCommGroup Z] {J : Type}
        (places : Finset (Ideal (RingOfIntegers F)))
        (X : Ideal (RingOfIntegers F) → J → (F →ₐ[ℚ] ℂ) → Z)
        {height rows sizeN window : ℕ} {D gap : ℝ},
        Module.finrank ℚ F ≤ (m n)^e → height * sizeN ^ rows ≤ 2^U →
        rows * window ≤ U →
        (∀ v ∈ places, ∀ i σ, ‖X v i σ‖ + 1 ≤ 2^W) →
        0 ≤ gap → gap ≤ 2^(-(P * R^D)) →
        (∀ v ∈ places, ∀ i, (∑ σ ∈ univ.filter (fun σ => ¬ pairedProlongation (F := F) G σ),
          Real.sqrt (Fintype.card (StationStreams (rows*window)
            (Fintype.card (sliceData height rows sizeN window)) copies)) * ‖X v i σ‖ ^ copies) ≤
          (2 : ℝ) ^ (P * R^(B-1))) ∧
        (∀ v ∈ places, ∀ i, (∑ σ ∈ univ.filter (pairedProlongation (F := F) G),
          Real.sqrt (Fintype.card (StationStreams (rows*window)
            (Fintype.card (sliceData height rows sizeN window)) copies)) *
            (copies * gap * (‖X v i σ‖ + 1) ^ copies)) ≤
          (2 : ℝ) ^ (-(P * R^D) + 2 * P * R^(B-1))) := by
  filter_upwards [disc_embedding_eventual h k A ha hc hB,
    h.m_top.eventually (grid_size hk e), h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.absorb k 5 1 0 (show 0 < 2*a by positivity)] with n hs he hm hr hu
  intro P copies hp ht R W U F G _ _ _ _ _ _ _ _ Z _ J places X height rows sizeN window D gap
    hd hw hwnd hx hg hg'
  rw [Real.rpow_one, Real.rpow_zero, mul_one] at hu
  have hm1 : (1 : ℝ) ≤ m n := by exact_mod_cast hm
  have hbig : 5 * (U : ℝ) ≤ W := by
    refine hu.trans ?_
    have hpos : 0 ≤ (d n : ℝ) ^ (2*a) := by positivity
    exact (le_mul_of_one_le_left hpos hm1).trans
      (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hpos) (Real.one_le_rpow hr hc))
  have hdeg : (Module.finrank ℚ F : ℝ) ≤ 2^W := by
    calc
      _ ≤ (2 : ℝ)^U := by exact_mod_cast hd.trans he
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) U])
  have hwidth := (disc_station_width height rows sizeN window).trans hw
  have hbits : 3 * ((rows * window : ℕ) : ℝ) + 2 * U ≤ W := by
    have h' : ((rows * window : ℕ) : ℝ) ≤ U := by exact_mod_cast hwnd
    linarith
  have both := fun v hv i => hs P copies hp ht (pairedProlongation (F := F) G)
    (X v i) hdeg hwidth hbits (hx v hv i) hg hg'
  exact ⟨fun v hv i => (both v hv i).1, fun v hv i => (both v hv i).2⟩

end Q484.Quant
