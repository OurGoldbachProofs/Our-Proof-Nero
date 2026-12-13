import GapsSieveRoughInsert
open Finset
namespace Gaps.Sieve
noncomputable section
variable {K W N p : ℕ} {r d : Fin K → ℕ}

theorem insertP_increases (hp : p.Prime) (r : Fin K → ℕ) (S : Finset (Fin K)) (i : Fin K) :
    r i ≤ insertP p r S i := by
  unfold insertP
  split
  · exact Nat.le_mul_of_pos_left _ hp.pos
  · exact le_rfl

private theorem rough_coord (hr : r ∈ box K W N) (i : Fin K) :
    (1 ≤ r i ∧ r i ≤ N) ∧ Squarefree (r i) ∧ (r i).Coprime W := by
  have h := Fintype.mem_piFinset.mp hr i
  simpa only [support, mem_filter, mem_Icc] using h

private theorem rough_coprime (hr : r ∈ box K (W*p) N) (i : Fin K) :
    p.Coprime (r i) :=
  (Nat.coprime_mul_iff_right.mp (rough_coord hr i).2.2).2.symm

private theorem rough_div (hp : p.Prime) (hr : r ∈ box K (W*p) N)
    (S : Finset (Fin K)) (i : Fin K) : p ∣ insertP p r S i ↔ i ∈ S := by
  by_cases h : i ∈ S
  · simp [insertP,h]
  · simp [insertP,h,hp.coprime_iff_not_dvd.mp (rough_coprime hr i)]

theorem crtFactor_insertP (H : Fin K → ℕ) (n : ℕ) (hp : p.Prime)
    (hr : r ∈ box K (W*p) N) (S : Finset (Fin K)) :
    crtFactor H (insertP p r S) n = (∏ j ∈ S, crtEntry p (H j) n) * crtFactor H r n := by
  have he : (∏ j ∈ S, crtEntry p (H j) n) =
      ∏ j, if j ∈ S then crtEntry p (H j) n else 1 := by
    rw [← prod_filter]
    simp
  rw [he,crtFactor,crtFactor,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S
  · rw [insertP,ite_eq_left h,ite_eq_left h,(rough_coprime hr i).primeFactors_mul,
      hp.primeFactors,singleton_union,prod_insert]
    exact fun hi => hp.coprime_iff_not_dvd.mp (rough_coprime hr i) (Nat.dvd_of_mem_primeFactors hi)
  · simp [insertP,h]

private theorem rough_surj (hp : p.Prime) (hd : d ∈ box K W N) :
    ∃ r ∈ box K (W*p) N, ∃ S : Finset (Fin K), insertP p r S = d := by
  let S := univ.filter fun i => p ∣ d i
  let r := fun i => if p ∣ d i then d i / p else d i
  refine ⟨r,Fintype.mem_piFinset.mpr ?_,S,?_⟩
  · intro i
    obtain ⟨⟨hpos,hle⟩,hsq,hcop⟩ := rough_coord hd i
    simp only [support,mem_filter,mem_Icc,r]
    by_cases h : p ∣ d i
    · rw [ite_eq_left h]
      have eq := Nat.mul_div_cancel' h
      have c := Nat.squarefree_mul_iff.mp (show Squarefree (p * (d i / p)) by rwa [eq])
      exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hpos h) hp.pos,(Nat.div_le_self _ _).trans hle⟩,
        c.2.2,Nat.coprime_mul_iff_right.mpr ⟨hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h),c.1.symm⟩⟩
    · rw [ite_eq_right h]
      exact ⟨⟨hpos,hle⟩,hsq,Nat.coprime_mul_iff_right.mpr ⟨hcop,(hp.coprime_iff_not_dvd.mpr h).symm⟩⟩
  · funext i
    by_cases h : p ∣ d i
    · simp [insertP,S,r,h,Nat.mul_div_cancel' h]
    · simp [insertP,S,r,h]

theorem sum_insertP (H : Fin K → ℕ) (n : ℕ) (f : (Fin K → ℕ) → ℝ)
    (hp : p.Prime) (hw : ¬ p ∣ W)
    (cut : ∀ d : Fin K → ℕ, (∃ i, N < d i) → f d = 0) :
    poly W N H f n = poly (W*p) N H (fun r =>
      ∑ S ∈ (univ : Finset (Fin K)).powerset, f (insertP p r S) * ∏ j ∈ S, crtEntry p (H j) n) n := by
  symm
  unfold poly
  simp_rw [sum_mul]
  rw [← sum_product']
  apply sum_bij_ne_zero (fun a _ _ => insertP p a.1 a.2)
  · rintro ⟨r,S⟩ h hn
    have hr := (mem_product.mp h).1
    apply Fintype.mem_piFinset.mpr
    intro i
    have le : insertP p r S i ≤ N := by
      by_contra! gt
      apply hn
      simp [cut _ ⟨i,gt⟩]
    obtain ⟨⟨pos,_⟩,sq,cop⟩ := rough_coord hr i
    have cw := (Nat.coprime_mul_iff_right.mp cop).1
    simp only [support,mem_filter,mem_Icc]
    refine ⟨⟨?_,le⟩,?_⟩
    · unfold insertP
      split
      · exact Nat.mul_pos hp.pos pos
      · exact pos
    · unfold insertP
      split
      · exact ⟨Nat.squarefree_mul_iff.mpr ⟨rough_coprime hr i,hp.squarefree,sq⟩,
          Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hw,cw⟩⟩
      · exact ⟨sq,cw⟩
  · rintro ⟨r,S⟩ h _ ⟨s,T⟩ h' _ eq
    change insertP p r S = insertP p s T at eq
    have st : S = T := by
      ext i
      rw [← rough_div hp (mem_product.mp h).1 S i,eq,rough_div hp (mem_product.mp h').1]
    subst T
    suffices r = s by rw [this]
    funext i
    have e := congrFun eq i
    by_cases hi : i ∈ S
    · simp only [insertP,ite_eq_left hi] at e
      exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · simpa [insertP,hi] using e
  · intro d hd hn
    obtain ⟨r,hr,S,rfl⟩ := rough_surj hp hd
    refine ⟨(r,S),mem_product.mpr ⟨hr,mem_powerset.mpr (subset_univ _)⟩,?_,rfl⟩
    rw [crtFactor_insertP H n hp hr S,← mul_assoc] at hn
    exact hn
  · rintro ⟨r,S⟩ h _
    exact (mul_assoc _ _ _).trans (congrArg (fun a => f (insertP p r S) * a)
      (crtFactor_insertP H n hp (mem_product.mp h).1 S).symm)

theorem sum_insertP_y (H : Fin K → ℕ) (n : ℕ)
    (hp : p.Prime) (hw : ¬ p ∣ W) (hN : 1 < N) :
    poly W N H (y N) n = poly (W*p) N H (fun r =>
      ∑ S ∈ (univ : Finset (Fin K)).powerset, y N (insertP p r S) * ∏ j ∈ S, crtEntry p (H j) n) n := by
  apply sum_insertP H n _ hp hw
  rintro d ⟨i,hi⟩
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have a : 1 ≤ Real.log (d i) / Real.log N :=
    (one_le_div hlog).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hi.le))
  have b := a.trans (single_le_sum (f := fun j => Real.log (d j) / Real.log N)
    (fun j _ => div_nonneg (Real.log_natCast_nonneg _) hlog.le) (mem_univ i))
  unfold y taper
  rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith only [b]) (by norm_num))),zero_mul]
#print axioms sum_insertP_y
end
end Gaps.Sieve
