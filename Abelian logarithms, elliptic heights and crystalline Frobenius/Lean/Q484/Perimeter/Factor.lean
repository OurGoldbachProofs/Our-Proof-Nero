import Q484.Perimeter.Readers

/-! Appendix B.2, lines 5272–5286. Rational Vandermonde inversion and the
finite sum of three local factors which copies and returns the wire. -/

namespace Q484.Perimeter

abbrev ReaderLabel (m q : ℕ) :=
  (Fin m → Fin (2 * (2 * q) + 1)) × Fin (2 * (m * (3 * q ^ 2)) + 1)

theorem readerLabel_card_le {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Fintype.card (ReaderLabel m q) ≤ (5 * q) ^ m * (7 * m * q ^ 2) := by
  simpa only [ReaderLabel, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    readerTestBases_bound hm hq

/-- The transpose Vandermonde system interpolates the desired moments. -/
private theorem reader_moments (L : ℕ) (x : Fin (2 * L + 1) → ℚ)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) (f : ℤ → ℚ) :
    ∃ w : Fin (2 * L + 1) → ℚ, ∀ i : ℤ, -(L : ℤ) ≤ i → i ≤ L →
      f i = ∑ j, w j * x j ^ i := by
  let A := (Matrix.vandermonde x).transpose
  let y := fun i : Fin (2 * L + 1) => f ((i.val : ℤ) - L)
  let v := (A⁻¹).mulVec y
  have hd : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h : A.mulVec v = y := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  refine ⟨fun j => v j * x j ^ L, ?_⟩
  intro i hi hi'
  let k : Fin (2 * L + 1) := ⟨(i + L).toNat, by omega⟩
  have hk : (k.val : ℤ) = L + i := by dsimp [k]; omega
  have hy : y k = f i := by unfold y; rw [hk]; congr 1; omega
  rw [← hy, ← h]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Matrix.vandermonde x) j k * v j = v j * x j ^ L * x j ^ i
  rw [Matrix.vandermonde_apply, mul_assoc,
    ← zpow_natCast (x j) L, ← zpow_add₀ (hn j), ← hk, zpow_natCast, mul_comm]

private theorem reader_delta (L : ℕ) :
    ∃ z w : Fin (2 * L + 1) → ℚ, (∀ j, 0 < z j) ∧
      ∀ n : ℤ, |n| ≤ L → (if n = 0 then (1 : ℚ) else 0) = ∑ j, w j * z j ^ n := by
  let z := fun j : Fin (2 * L + 1) => (j.val : ℚ) + 1
  have hp (j) : 0 < z j := by unfold z; positivity
  have hi : Function.Injective z := by
    intro j k h
    unfold z at h
    exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  obtain ⟨w, hw⟩ := reader_moments L z hi (fun j => (hp j).ne')
    (fun n => if n = 0 then 1 else 0)
  exact ⟨z, w, hp, fun n hn => hw n (abs_le.mp hn).1 (abs_le.mp hn).2⟩

private def readerInt {m q : ℕ} (i : Fin m → Fin q) : Fin m → ℤ := fun k => (i k).val

private theorem readerInt_inj {m q : ℕ} : Function.Injective (@readerInt m q) := by
  intro i j h
  funext k
  exact Fin.ext (Nat.cast_injective (congrFun h k : ((i k).val : ℤ) = (j k).val))

private theorem reader_indicator {m q : ℕ} (i u v g : Fin m → Fin q) :
    (if g = i ∧ u = v then (1 : ℚ) else 0) =
      (∏ k, if readerLinear (readerInt i k) (readerInt u k) (readerInt v k)
        (readerInt g k) = 0 then (1 : ℚ) else 0) *
      (if (∑ k, readerQuadratic (readerInt i k) (readerInt u k) (readerInt v k)
        (readerInt g k)) = 0 then (1 : ℚ) else 0) := by
  have ht := readerTests_iff (readerInt i) (readerInt u) (readerInt v) (readerInt g)
  rw [readerInt_inj.eq_iff, readerInt_inj.eq_iff] at ht
  by_cases h : g = i ∧ u = v
  · obtain ⟨hl, hs⟩ := ht.mpr h
    rw [ite_eq_left h, ite_eq_left hs, mul_one]
    symm
    exact Finset.prod_eq_one fun k _ => ite_eq_left (hl k)
  rw [if_neg h]
  by_cases hs : (∑ k, readerQuadratic (readerInt i k) (readerInt u k)
      (readerInt v k) (readerInt g k)) = 0
  · have hl : ¬ ∀ k, readerLinear (readerInt i k) (readerInt u k)
        (readerInt v k) (readerInt g k) = 0 := fun hl => h (ht.mp ⟨hl, hs⟩)
    obtain ⟨k, hk⟩ := not_forall.mp hl
    symm
    refine mul_eq_zero.mpr (Or.inl ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact if_neg hk
  · rw [if_neg hs, mul_zero]

private def readerTerm {m : ℕ} (z : Fin m → ℚ) (w : ℚ) (a : Fin m → ℤ × ℤ) : ℚ :=
  (∏ k, z k ^ (a k).1) * w ^ (∑ k, (a k).2)

theorem readerFactorization (m q : ℕ) :
    ∃ (A B : ReaderLabel m q → (Fin m → Fin q) → (Fin m → Fin q) → ℚ)
      (X : ReaderLabel m q → (Fin m → Fin q) → ℚ),
      ∀ i u v g, (if g = i ∧ u = v then (1 : ℚ) else 0) =
        ∑ t, A t i u * B t i v * X t g := by
  obtain ⟨z, c, hz, hc⟩ := reader_delta (2 * q)
  obtain ⟨w, d, hw, hd⟩ := reader_delta (m * (3 * q ^ 2))
  let T := fun t : ReaderLabel m q => readerTerm (fun k => z (t.1 k)) (w t.2)
  refine ⟨fun t i u => ((∏ k, c (t.1 k)) * d t.2) *
            T t (fun k => readerLocalA (readerInt i k) (readerInt u k)),
          fun t i v => T t (fun k => readerLocalB (readerInt i k) (readerInt v k)),
          fun t g => T t (fun k => readerLocalX (readerInt g k)), ?_⟩
  intro i u v g
  obtain ⟨hl, hs⟩ := readerTests_bounds i u v g
  rw [Fintype.card_fin] at hs
  have he (k : Fin m) := hc (readerLinear (readerInt i k) (readerInt u k)
    (readerInt v k) (readerInt g k)) (by push_cast; exact hl k)
  have hf := hd (∑ k, readerQuadratic (readerInt i k) (readerInt u k)
    (readerInt v k) (readerInt g k)) (by push_cast; exact hs)
  rw [reader_indicator, hf]
  simp only [he]
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, mul_mul_mul_comm,
    readerTests_factor (readerInt i) (readerInt u) (readerInt v) (readerInt g)
      (fun k => z (a k)) (w b) (fun k => (hz _).ne') (hw _).ne']
  simp only [T, readerTerm, mul_assoc]

end Q484.Perimeter
