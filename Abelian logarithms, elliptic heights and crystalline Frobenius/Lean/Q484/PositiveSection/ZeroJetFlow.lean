import Q484.PositiveSection.ZeroJetEval
import Q484.Readout.FlowLift
import Q484.Readout.FlowMass

namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.Smooth NumberField MvPolynomial
variable {F I U : Type*} [Field F] [NumberField F] {l : ℕ}

private theorem zeroJetSumBound {A : Type*} (v : FinitePlace F) (s : Finset A) (f : A → F)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max v _ _).trans (max_le (hf i) ih)

private theorem zeroJetPartial (v : FinitePlace F) (p : MvPolynomial I F)
    (A : ℝ) (h : ∀ m, v (p.coeff m) ≤ Real.exp A) (j : I) (m : I →₀ ℕ) :
    v ((pderiv j p).coeff m) ≤ Real.exp A := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  refine zeroJetSumBound v _ _ (Real.exp_pos _).le ?_
  intro n
  rw [pderiv_monomial, coeff_monomial]
  split
  · have hn : v ((n j : ℕ) : F) ≤ 1 :=
      (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v)
    rw [map_mul]
    simpa only [mul_comm] using
      (mul_le_of_le_one_right (NonnegHomClass.apply_nonneg v (p.coeff n)) hn).trans (h n)
  · rw [map_zero]
    exact (Real.exp_pos _).le

variable [Fintype I]

private theorem zeroJetFlowFinite (v : FinitePlace F) (W : I → MvPolynomial I F)
    (p : MvPolynomial I F) (A B : ℝ)
    (hp : ∀ m, v (p.coeff m) ≤ Real.exp A)
    (hw : ∀ j m, v ((W j).coeff m) ≤ Real.exp B) (m : I →₀ ℕ) :
    v ((∑ j, W j * pderiv j p).coeff m) ≤ Real.exp (A + B) := by
  classical
  rw [coeff_sum]
  refine zeroJetSumBound v _ _ (Real.exp_pos _).le ?_
  intro j
  conv_lhs => rw [MvPolynomial.as_sum (W j), Finset.sum_mul, coeff_sum]
  refine zeroJetSumBound v _ _ (Real.exp_pos _).le ?_
  intro n
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, add_comm A, Real.exp_add]
    exact mul_le_mul (hw j n) (zeroJetPartial v p A hp j _)
      (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le
  · rw [map_zero]
    exact (Real.exp_pos _).le

private theorem zeroJetMass (v : InfinitePlace F) (p : MvPolynomial I F)
    (d : ℕ) (A : ℝ) (hd : p.totalDegree ≤ d)
    (hp : ∀ m, ‖v.embedding (p.coeff m)‖ ≤ Real.exp A) :
    simplexMass (MvPolynomial.map v.embedding p) ≤
      ((d : ℝ) + 1)^Fintype.card I * Real.exp A := by
  classical
  unfold simplexMass
  rw [support_map_of_injective p v.embedding.injective]
  simp only [coeff_map]
  refine (Finset.sum_le_sum (fun m _ => hp m)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Q484.Tensor.joint_support_card p hd)
    (Real.exp_pos _).le


set_option maxHeartbeats 3200000 in
theorem zeroJetFlow (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (K d e : ℕ) (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (f g : FinitePlace F → ℝ) (a b : InfinitePlace F → ℝ)
    (hg : ∀ v, 0 ≤ g v) (hb : ∀ v, 0 ≤ b v)
    (hp : ∀ (v : FinitePlace F) u m, v ((q u).coeff m) ≤ Real.exp (f v))
    (hw : ∀ (v : FinitePlace F) i j m, v ((W i j).coeff m) ≤ Real.exp (g v))
    (hq : ∀ (v : InfinitePlace F) u m, ‖v.embedding ((q u).coeff m)‖ ≤ Real.exp (a v))
    (hw' : ∀ (v : InfinitePlace F) i j m, ‖v.embedding ((W i j).coeff m)‖ ≤ Real.exp (b v)) :
    let P := fun (n : ℕ) (w : Fin n → Fin l) (u : U) =>
      wordDeriv (fun i p => ∑ j, W i j * pderiv j p) w (q u)
    (∀ n ≤ K, ∀ w u, (P n w u).totalDegree ≤ d + K * e) ∧
    (∀ (v : FinitePlace F) n, n ≤ K → ∀ w u m,
      v ((P n w u).coeff m) ≤ Real.exp (f v + K * g v)) ∧
    (∀ (v : InfinitePlace F) n, n ≤ K → ∀ w u m,
      ‖v.embedding ((P n w u).coeff m)‖ ≤ Real.exp (a v +
        Real.log (((d:ℝ)+1)^Fintype.card I) + K * (b v +
          Real.log ((((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I)*(((d+K*e:ℕ):ℝ)+1))))) := by
  classical
  intro P
  have step (n : ℕ) (w : Fin (n+1) → Fin l) (u : U) :
      P (n+1) w u = ∑ j, W (w (Fin.last n)) j * pderiv j (P n (Fin.init w) u) := by
    unfold P
    conv_lhs => rw [← Fin.snoc_init_self w, wordDeriv_snoc]
  have deg (n : ℕ) (w : Fin n → Fin l) (u : U) : (P n w u).totalDegree ≤ d + n * e := by
    induction n with
    | zero => simpa only [P, wordDeriv, Nat.zero_mul, Nat.add_zero] using hd u
    | succ n ih =>
      rw [step]
      apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ _)
        ((flowDegree_partial _ _).trans (ih (Fin.init w)))).trans ?_)
      rw [Nat.succ_mul]
      omega
  have degree (n : ℕ) (hn : n ≤ K) (w : Fin n → Fin l) (u : U) :
      (P n w u).totalDegree ≤ d + K * e :=
    (deg n w u).trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right e hn))
  refine ⟨degree, ?_, ?_⟩
  · intro v n hn w u m
    have bound (r : ℕ) (z : Fin r → Fin l) (t : I →₀ ℕ) :
        v ((P r z u).coeff t) ≤ Real.exp (f v + r * g v) := by
      induction r generalizing t with
      | zero => simpa only [P, wordDeriv, Nat.cast_zero, zero_mul, add_zero] using hp v u t
      | succ r ih =>
        rw [step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact zeroJetFlowFinite v _ _ _ _ (ih (Fin.init z)) (hw v _) t
    exact (bound n w m).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hg v))))
  · intro v n hn w u m
    let D := ((d:ℝ)+1)^Fintype.card I
    let E := ((e:ℝ)+1)^Fintype.card I
    let L := (((Fintype.card I:ℝ)+1)*E)*(((d+K*e:ℕ):ℝ)+1)
    have hD : 1 ≤ D := one_le_pow₀ (by simp)
    have hE : 1 ≤ E := one_le_pow₀ (by simp)
    have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) hE) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hL' := add_nonneg (hb v) (Real.log_nonneg hL)
    have bound (r : ℕ) (hr : r ≤ K) (z : Fin r → Fin l) :
        simplexMass (MvPolynomial.map v.embedding (P r z u)) ≤
          Real.exp (a v + Real.log D + r * (b v + Real.log L)) := by
      induction r with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero, Real.exp_add,
          Real.exp_log (zero_lt_one.trans_le hD), mul_comm]
        exact zeroJetMass v (q u) d (a v) (hd u) (hq v u)
      | succ r ih =>
        have hr' : r ≤ K := Nat.le_of_succ_le hr
        have hB : 0 ≤ E * Real.exp (b v) := mul_nonneg (zero_le_one.trans hE) (Real.exp_pos _).le
        rw [step]
        refine (flowMass_step v.embedding (W (z (Fin.last r))) hB
          (fun j => zeroJetMass v _ e _ (he _ j) (hw' v _ j)) _).trans ?_
        have hdeg : ((P r (Fin.init z) u).totalDegree : ℝ) ≤ ((d+K*e:ℕ):ℝ) + 1 :=
          (Nat.cast_le.mpr (degree r hr' _ _)).trans (le_add_of_nonneg_right zero_le_one)
        have hbase : (Fintype.card I:ℝ) * (E * Real.exp (b v)) *
            ((P r (Fin.init z) u).totalDegree:ℝ) ≤ Real.exp (b v + Real.log L) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hL)]
          refine (mul_le_mul (mul_le_mul_of_nonneg_right
            (show (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ) + 1 by simp) hB)
            hdeg (by positivity) (by positivity)).trans ?_
          unfold L
          exact le_of_eq (by ring)
        refine (mul_le_mul hbase (ih hr' (Fin.init z)) (simplexMass_nonneg _)
          (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact le_of_eq (congrArg Real.exp (by push_cast; ring))
    have hterm := simplexMass_partial (MvPolynomial.map v.embedding (P n w u)) {m}
    rw [Finset.sum_singleton, coeff_map] at hterm
    exact (hterm.trans (bound n hn w)).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hL')))

end Q484.PositiveSection
