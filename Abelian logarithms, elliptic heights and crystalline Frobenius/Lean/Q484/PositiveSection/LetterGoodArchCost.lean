import Q484.PositiveSection.LetterGoodArch
import Q484.AddChange.LetterEnvelope

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open NumberField Module Q484.Local Q484.AddChange Q484.Readout Q484.Geometry

set_option maxHeartbeats 1200000 in
theorem letterGoodArchCost {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {I D₀ S : Type} [Fintype I] (source : I → FullGrid (Fin n) N)
    (raw : S → Matrix (I × D₀) (I × D₀) L) (arch : InfinitePlace L → I → Prop)
    (D J bits m₀ : ℕ) (B δ₀ r M₁ A : ℝ) (δ : S → ℂ)
    (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁) (hB : 0 ≤ B)
    (hδ : ∀ u, ‖δ u‖ ≤ δ₀)
    (hheight : ∀ (l : InfinitePlace L) i, arch l i →
      rowHeight C Q label (source i) l.embedding ≤ 2 * Real.exp A)
    (hraw : ∀ u (ψ : L →+* ℂ) i k s, ‖ψ (raw u (i,k) (i,s))‖ ≤
      (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (B * Real.exp ‖δ u‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C Q label (source i) ψ * 2 ^ n)^D /
          rowGridRadius C Q label (source i) ψ r M₁ m₀ ^ J)) :
    let aMax := (letterArchCost D J bits n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
      m₀ B δ₀ r M₁ + ((D : ℝ) + J * m₀) * A) / Real.log 2
    ∃ aa : InfinitePlace L → ℝ, (∀ v, 0 ≤ aa v) ∧
      (∀ (l : InfinitePlace L) u i, i ∉ (Finset.univ.filter fun j => ¬ arch l j) → ∀ k s,
        ‖l.embedding (raw u (i,k) (i,s))‖ ≤ (2 : ℝ) ^ aa l) ∧
      (∀ v, aa v ≤ aMax) ∧ coefficientCost ∅ (fun _ => 0) aa = aMax := by
  intro aMax
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ aMax := div_nonneg (add_nonneg
    (letterArchCost_nonneg D J bits n _ m₀ B δ₀ r M₁ hB hr hr' hM)
    (mul_nonneg (by positivity) hA)) ht.le
  refine ⟨fun _ => aMax, fun _ => ha, ?_, fun _ => le_rfl, ?_⟩
  · intro l u i hi k s
    have h : arch l i := by simpa using hi
    unfold aMax
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ ht.ne']
    exact (hraw u l.embedding i k s).trans (letterArch C Q label (source i) l.embedding
      D J bits m₀ hA (hheight l i h) hr hr' hM hB (hδ u))
  · have hdeg : (finrank ℚ L : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < finrank ℚ L from Module.finrank_pos).ne'
    rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hdeg, one_mul]

theorem letterArchCost_le_letterCost (bits D a b₀ J n card m₀ : ℕ)
    (B δ₀ r M₁ Hf Ha A : ℝ) (hf : 0 ≤ Hf) (ha : A ≤ Ha) :
    letterArchCost D J bits n card m₀ B δ₀ r M₁ + ((D : ℝ) + J * m₀) * A ≤
      letterCost bits D a b₀ J n card m₀ B δ₀ r M₁ Hf Ha := by
  have hlog (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ k from h))
  have hb := hlog b₀
  have hj := hlog J
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold letterCost
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))

theorem letterGoodArchScale {R H : ℝ} {N : ℕ} (d : ℕ)
    (hR : 1 ≤ R) (hN : R ≤ N) (hH : 0 ≤ H) :
    0 ≤ (d : ℝ) * Real.log R ∧ R ^ d ≤ 2 * Real.exp ((d : ℝ) * Real.log R) ∧
    (d : ℝ) * Real.log R ≤ (H + d) * (1 + Real.log N) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hl := Real.log_nonneg hR
  have hn := Real.log_le_log hr hN
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hl, ?_, ?_⟩
  · rw [← Real.log_pow, Real.exp_log (pow_pos hr d)]
    exact le_mul_of_one_le_left (pow_nonneg hr.le d) (by norm_num)
  · exact mul_le_mul (le_add_of_nonneg_left hH)
      (hn.trans (le_add_of_nonneg_left zero_le_one)) hl (by positivity)

end Q484.PositiveSection

