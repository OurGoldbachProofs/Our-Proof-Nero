import GapsSieveRoughLip
import GapsSieveTenEncode
import GapsSieveHarmonic
open Filter Finset
namespace Gaps.Sieve

private theorem abs_entry_prod {d W X n h : ℕ} (hd : d ∈ support W X)
    (hn : n+h ≠ 0) :
    |∏ p ∈ d.primeFactors, crtEntry p h n| =
    ((eraseD (n+h).primeFactors d).totient : ℝ)⁻¹ := by
  have hs := (mem_filter.mp (eraseD_mem (n+h).primeFactors hd)).2.1
  have ht := Nat.totient_mul_prod_primeFactors (eraseD (n+h).primeFactors d)
  rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm _ (eraseD _ _)] at ht
  have ht' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) ht
  rw [ht',Nat.cast_prod,← prod_inv_distrib,eraseD_factors,abs_prod,
    ← prod_inter_mul_prod_sdiff _ (n+h).primeFactors]
  have bad : (∏ p ∈ d.primeFactors ∩ (n+h).primeFactors, |crtEntry p h n|) = 1 := by
    apply prod_eq_one
    intro p hp
    simp [crtEntry,Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2]
  rw [bad,one_mul]
  apply prod_congr rfl
  intro p hp
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  have prime := Nat.prime_of_mem_primeFactors a
  have no : ¬ p ∣ n+h := fun dv => b (Nat.mem_primeFactors.mpr ⟨prime,dv,hn⟩)
  rw [crtEntry,ite_eq_right no,Nat.cast_sub prime.one_le,Nat.cast_one,abs_of_nonneg]
  exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast prime.one_le))

private theorem abs_entry_sum (W X : ℕ) {n h : ℕ} (hn : n+h ≠ 0) :
    (∑ d ∈ support W X, |∏ p ∈ d.primeFactors, crtEntry p h n|) ≤
      2^(n+h).primeFactors.card * mass W X := by
  let D := (n+h).primeFactors
  let f := fun d : ℕ => (D.filter fun p => p ∣ d, eraseD D d)
  calc
    _ ≤ ∑ z ∈ D.powerset ×ˢ support W X, ((z.2.totient:ℝ)⁻¹) := by
      refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · intro d hd e he eq
        apply eraseD_inj (D:=D) hd he (congrArg Prod.snd eq)
        intro p hp
        have a : D.filter (fun i => i ∣ d) = D.filter (fun i => i ∣ e) := congrArg Prod.fst eq
        simpa [hp] using Finset.ext_iff.mp a p
      · intro z hz
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _), eraseD_mem D hd⟩
      · intro d hd
        exact (abs_entry_prod hd hn).le
    _ = _ := by
      rw [sum_product]
      change (∑ _ ∈ D.powerset, mass W X) = _
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

private theorem rough_prime_count {N x : ℕ} {c : ℝ} (hc : 0 < c) (hN : 1 < N)
    (hx : 0 < x) (hx' : (x:ℝ) ≤ (N:ℝ)^2)
    (rough : ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬p∣x) :
    x.primeFactors.card ≤ ⌈2/c⌉₊ := by
  have h : (N:ℝ)^(c * x.primeFactors.card) ≤ (N:ℝ)^2 := by
    rw [Real.rpow_mul_natCast (by positivity),← prod_const]
    refine le_trans (b := ∏ p ∈ x.primeFactors, (p:ℝ)) ?_ ?_
    · apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      exact le_of_not_ge (fun he => rough p (Nat.prime_of_mem_primeFactors hp)
        (Nat.le_floor he) (Nat.dvd_of_mem_primeFactors hp))
    · rw [← Nat.cast_prod]
      exact le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))) hx'
  have hb : c * x.primeFactors.card ≤ 2 := by
    by_contra! ha
    rw [← Real.rpow_two] at h
    exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ)<N) ha).not_ge h
  exact_mod_cast ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hb) :
    (x.primeFactors.card:ℝ) ≤ 2/c).trans (Nat.le_ceil _)

private theorem rough_y_le {K N W : ℕ} {d : Fin K → ℕ} (hN : 1 < N)
    (hd : d ∈ box K W N) : |y N d| ≤ 1 := by
  rw [y,abs_mul,abs_prod]
  apply mul_le_one₀ _ (by exact prod_nonneg fun i _ => abs_nonneg _) _
  · rw [taper,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · refine prod_le_one₀ (fun i _ => abs_nonneg _) ?_
    intro i _
    have h := (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).1).1
    exact rough_varG K (div_nonneg (Real.log_nonneg (by exact_mod_cast h))
      (Real.log_nonneg (by exact_mod_cast hN.le)))

theorem rough_abs (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (w W : ℕ) (H : Fin K → ℕ) (n : ℕ),
    (W:ℝ) ≤ (Real.log N)^A → Good w W N H → n ∈ Ioc N (2*N) →
    (∀ i : Fin K, ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬p∣n+H i) →
    |poly W N H (y N) n| ≤ C*(varB W N)^K := by
  refine ⟨((2:ℝ)^⌈2/c⌉₊ * 2)^K,by positivity,?_⟩
  intro A
  filter_upwards [eventually_ge_atTop 3, harmonic_asymp (s:=1) (C:=(A:ℝ)) (ε:=1)
    zero_le_one zero_lt_one, varB_pos] with N hn hm hB
  intro w W H n hw good hn' rough
  have hN : 1 < N := by omega
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have logle : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))]
  have hpow : (W:ℝ) ≤ (N:ℝ)^(A:ℝ) := by
    rw [Real.rpow_natCast]
    exact hw.trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) logle _)
  have hmass : mass W N ≤ 2*varB W N := by
    have h := (hm W good.pos hpow).2
    rw [Real.rpow_one,Nat.floor_natCast] at h
    have ha := good.pos
    have hb := Nat.totient_pos.mpr ha
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (W:ℝ)/W.totient by positivity)
    refine h.trans ?_
    unfold varB
    field_simp
    linarith
  have hcoord : ∀ i : Fin K,
      (∑ d ∈ support W N, |∏ p ∈ d.primeFactors, crtEntry p (H i) n|) ≤
      2^⌈2/c⌉₊ * 2 * varB W N := by
    intro i
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn'
    have px : 0 < n+H i := by omega
    have bd : ((n+H i:ℕ):ℝ) ≤ (N:ℝ)^2 := by
      rw [Nat.cast_add]
      have h' : (n:ℝ) ≤ 2*N := by exact_mod_cast hi
      nlinarith [good.bound i]
    apply (abs_entry_sum W N px.ne').trans
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num)
      (rough_prime_count hc hN px bd (rough i))) hmass
      (sum_nonneg fun _ _ => by positivity) (by positivity)
  unfold poly
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ box K W N, ∏ i, |∏ p ∈ (d i).primeFactors, crtEntry p (H i) n| := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul,crtFactor,abs_prod]
      exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (rough_y_le hN hd)
    _ ≤ _ := by
      rw [box,sum_prod_piFinset (support W N) (fun i : Fin K => fun d : ℕ => |∏ p ∈ d.primeFactors, crtEntry p (H i) n|),← mul_pow]
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (s:=univ) (f:=fun i : Fin K => ∑ d ∈ support W N, |∏ p ∈ d.primeFactors, crtEntry p (H i) n|) (g:=fun _ => 2^⌈2/c⌉₊ * 2 * varB W N) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => hcoord i)

#print axioms rough_abs
end Gaps.Sieve
