import SymAvoidDef
import SymAvoidArith
open MeasureTheory
open scoped ENNReal
namespace SymPrime

theorem near_measurable (D r q M s : ℕ) : MeasurableSet {ω | near D r q M s ω} := by
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  rintro ω ⟨h,j,v,hp,hm,hj,hv,le,hd⟩
  refine ⟨⋂ i : Fin r, {w : Ω | |w (↑(j i * h)) - j i * v| < ((2:ℝ)⁻¹)^s},
    fun w hw => ⟨h,j,v,hp,hm,hj,hv,le,Set.mem_iInter.mp hw⟩,
    isOpen_iInter_of_finite (fun i => isOpen_lt (by fun_prop) continuous_const), Set.mem_iInter.mpr hd⟩

private def hits (r : ℕ) (x : Fin r → ℝ) (t : ℝ) : Set Ω :=
  {ω | ∃ n : Fin r → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧ ∀ i, |ω (n i) - x i| < t}

theorem Sieve.near_sum {μ : Measure Ω} (hs : Sieve μ) (D r q M : ℕ) (hr : D + 1 < r) :
    (∑' s, μ {ω | near D r q M s ω}) ≠ ∞ := by
  classical
  obtain ⟨C,hC,h⟩ := hs r (by omega)
  let B := C * (q : ℝ≥0∞)^r * ENNReal.ofReal (((M:ℝ)+1)*((q:ℝ)+1)^r)
  have bnd : ∀ s : ℕ, μ {ω | near D r q M s ω} ≤ B * ENNReal.ofReal ((2:ℝ)⁻¹)^s := by
    intro s
    let τ := ((2:ℝ)⁻¹)^s
    have pt : 0 < τ := by unfold τ; positivity
    let K := (M+1)*2^(s*(D+1))
    let X := (Fin r → Fin q) × Fin K
    let A := fun a : X => hits r (fun i => ((a.1 i).val:ℝ) * (a.2.val * τ)) (((q:ℝ)+1)*τ)
    have sub : {ω | near D r q M s ω} ⊆ ⋃ a : X, A a := by
      rintro ω ⟨m,j,v,hp,hm,hj,hv,le,hd⟩
      obtain ⟨k,hk⟩ := grid_round s D M v hv le
      refine Set.mem_iUnion.mpr ⟨⟨fun i => ⟨j i,(hj i).2⟩,k⟩,fun i => j i * m,
        fun i l il => Nat.mul_lt_mul_of_pos_right (hm il) hp,fun i => Nat.mul_pos (hj i).1 hp,?_⟩
      intro i
      change |ω ↑(j i * m) - j i * (k.val * τ)| < _
      have aux : |(j i:ℝ) * (v - k.val * τ)| ≤ q * τ := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (by exact_mod_cast (hj i).2.le) hk.le (abs_nonneg _) (by positivity)
      rw [show ω ↑(j i * m) - j i * (k.val * τ) =
        (ω ↑(j i * m) - j i * v) + j i * (v - k.val * τ) by ring, add_mul (q:ℝ) 1 τ, one_mul, add_comm ((q:ℝ)*τ)]
      exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hd i) aux)
    refine (measure_mono sub).trans ((measure_iUnion_fintype_le μ A).trans
      ((Finset.sum_le_sum (fun a _ => h (fun i => (((a : X).1 i).val:ℝ) * (a.2.val * τ))
        (((q:ℝ)+1)*τ) (by positivity))).trans ?_))
    have rate := ENNReal.ofReal_le_ofReal (grid_rate s D r q M hr)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity) r, ENNReal.ofReal_mul (show 0 ≤ ((M:ℝ)+1)*((q:ℝ)+1)^r by positivity),
        ENNReal.ofReal_pow (by positivity) s] at rate
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat] at rate
    simp only [Finset.sum_const, Finset.card_univ, X, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    unfold B τ
    convert mul_le_mul_right rate (C * (q:ℝ≥0∞)^r) using 1 <;> ring
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum bnd).trans_lt ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hb : B ≠ ∞ := by unfold B; finiteness
  refine ENNReal.mul_lt_top hb.lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr ?_))
  exact ne_of_gt (tsub_pos_of_lt (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)))

#print axioms Sieve.near_sum
end SymPrime
