import Mathlib
open Finset
namespace Gaps.Overlap

private theorem crt_combine {Q : Finset ℕ} {n m : ℕ}
    (hp : ∀ p ∈ Q, Nat.Prime p) (h : ∀ p ∈ Q, n ≡ m [MOD p]) :
    n ≡ m [MOD ∏ p ∈ Q, p] := by
  induction Q using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p Q hnot ih =>
    have prime := hp p (mem_insert_self ..)
    have ps : ∀ q ∈ Q, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ Q, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes prime (ps q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hnot, ← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨h p (mem_insert_self ..), ih ps fun q hq => h q (mem_insert_of_mem hq)⟩

private theorem crt_interval (Q A : Finset ℕ) (b : ℕ)
    (hp : ∀ p ∈ Q, Nat.Prime p) :
    ((Ioc b (b + ∏ p ∈ Q, p)).filter fun n => ∀ p ∈ Q, ∃ a ∈ A, p ∣ n+a).card =
      ∏ p ∈ Q, (A.image (· % p)).card := by
  classical
  let D := ∏ p ∈ Q, p
  let f : ℕ → Q → ℕ := fun n p => (-(n : ZMod p.val)).val
  have inj : Set.InjOn f (Ioc b (b+D)) := by
    intro n hn m hm eq
    have h : n ≡ m [MOD D] := by
      apply crt_combine hp
      intro p hq
      let : NeZero p := ⟨(hp p hq).ne_zero⟩
      exact (ZMod.natCast_eq_natCast_iff ..).mp
        (neg_injective ((ZMod.val_injective p) (congrFun eq ⟨p,hq⟩)))
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    rcases lt_trichotomy n m with lt|eq|gt
    · have := Nat.le_of_dvd (by omega : 0 < m-n) ((Nat.modEq_iff_dvd' lt.le).mp h)
      omega
    · exact eq
    · have := Nat.le_of_dvd (by omega : 0 < n-m) ((Nat.modEq_iff_dvd' gt.le).mp h.symm)
      omega
  have all : (Ioc b (b+D)).image f = Fintype.piFinset (fun p : Q => range p.val) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨n,_,rfl⟩ := mem_image.mp hv
      apply Fintype.mem_piFinset.mpr
      intro p
      let : NeZero p.val := ⟨(hp p p.property).ne_zero⟩
      exact mem_range.mpr (ZMod.val_lt _)
    · rw [card_image_of_injOn inj, Nat.card_Ioc, Nat.add_sub_cancel_left, Fintype.card_piFinset]
      simp only [card_range]
      exact (prod_coe_sort Q (fun p => p)).le
  have test (p n a : ℕ) (h : p ∈ Q) :
      a % p = f n ⟨p,h⟩ ↔ p ∣ n+a := by
    let : NeZero p := ⟨(hp p h).ne_zero⟩
    change a % p = (-(n : ZMod p)).val ↔ _
    rw [← ZMod.val_natCast, (ZMod.val_injective p).eq_iff,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, add_eq_zero_iff_eq_neg]
  have filtered : ((Ioc b (b+D)).filter fun n => ∀ p ∈ Q, ∃ a ∈ A, p ∣ n+a).image f =
      Fintype.piFinset (fun p : Q => A.image (· % p.val)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      apply Fintype.mem_piFinset.mpr
      intro p
      obtain ⟨a,ha,hh⟩ := (mem_filter.mp hn).2 _ p.property
      exact mem_image.mpr ⟨a,ha,(test p n a p.property).mpr hh⟩
    · intro hv
      have he := Fintype.mem_piFinset.mp hv
      have full : v ∈ (Ioc b (b+D)).image f := by
        rw [all]
        apply Fintype.mem_piFinset.mpr
        intro p
        obtain ⟨a,_,eq⟩ := mem_image.mp (he p)
        exact mem_range.mpr (eq ▸ Nat.mod_lt a (hp _ p.property).pos)
      obtain ⟨n,hn,rfl⟩ := mem_image.mp full
      refine mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,?_⟩,rfl⟩
      intro p h
      obtain ⟨a,ha,eq⟩ := mem_image.mp (he ⟨p,h⟩)
      exact ⟨a,ha,(test p n a h).mp eq⟩
  have e := congrArg Finset.card filtered
  rw [card_image_of_injOn (inj.mono (filter_subset _ _)), Fintype.card_piFinset] at e
  exact e.trans (prod_coe_sort Q (fun p => (A.image (· % p)).card))

private theorem crt_partial (f : ℕ → ℝ) (D : ℕ) (hd : 0 < D) (r : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (full : ∀ b, ∑ n ∈ Ioc b (b+D), f n = D*r) (b l : ℕ) :
    |(∑ n ∈ Ioc b (b+l), f n) - l*r| ≤ D := by
  have bounds (m : ℕ) : 0 ≤ ∑ n ∈ Ioc b (b+m), f n ∧
      ∑ n ∈ Ioc b (b+m), f n ≤ (m:ℝ) := by
    refine ⟨sum_nonneg fun i _ => (hf i).1,?_⟩
    simpa using (sum_le_sum (s := Ioc b (b+m)) (fun i _ => (hf i).2))
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h : l < D
    · have hh := bounds D
      rw [full] at hh
      have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
      have hr := nonneg_of_mul_nonneg_right hh.1 hd'
      have hl : (l:ℝ) ≤ D := by exact_mod_cast h.le
      have le := mul_le_mul_of_nonneg_right hl hr
      obtain ⟨a,c⟩ := bounds l
      exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hr]⟩
    · have eq := sum_Ioc_consecutive f (show b ≤ b+(l-D) by omega)
        (show b+(l-D) ≤ b+l by omega)
      have he : ∑ n ∈ Ioc (b+(l-D)) (b+l), f n = D*r := by
        simpa only [show b+(l-D)+D = b+l by omega] using full (b+(l-D))
      rw [← eq,he,show (l:ℝ) = ((l-D:ℕ):ℝ) + D by exact_mod_cast (show l = l-D+D by omega),add_mul,add_sub_add_right_eq_sub]
      exact ih (l-D) (by omega)

theorem crt_error_Ioc (Q A : Finset ℕ) (N X : ℕ) (hp : ∀ p ∈ Q, Nat.Prime p) :
    |(∑ n ∈ Ioc N (N+X), if ∀ p ∈ Q, ∃ a ∈ A, p ∣ n+a then (1:ℝ) else 0)
       - (X:ℝ) * ∏ p ∈ Q, ((A.image (· % p)).card : ℝ) / p| ≤ ∏ p ∈ Q, (p:ℝ) := by
  rw [← Nat.cast_prod]
  apply crt_partial _ _ (prod_pos fun p h => (hp p h).pos)
  · intro n
    split <;> norm_num
  · intro b
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, crt_interval Q A b hp, Nat.cast_prod,
      Nat.cast_prod, prod_div_distrib]
    exact (mul_div_cancel₀ _ (show (∏ p ∈ Q, (p:ℝ)) ≠ 0 from
      prod_ne_zero_iff.mpr fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)).symm

theorem crt_error_sum (Q A : Finset ℕ) (N : ℕ) (hp : ∀ p ∈ Q, Nat.Prime p) :
    |(∑ n ∈ Ioc N (2*N), if ∀ p ∈ Q, ∃ a ∈ A, p ∣ n+a then (1:ℝ) else 0)
       - (N:ℝ) * ∏ p ∈ Q, ((A.image (· % p)).card : ℝ) / p| ≤ ∏ p ∈ Q, (p:ℝ) := by
  rw [two_mul, ← Nat.cast_prod]
  apply crt_partial _ _ (prod_pos fun p h => (hp p h).pos)
  · intro n
    split <;> norm_num
  · intro b
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, crt_interval Q A b hp, Nat.cast_prod,
      Nat.cast_prod, prod_div_distrib]
    exact (mul_div_cancel₀ _ (show (∏ p ∈ Q, (p:ℝ)) ≠ 0 from
      prod_ne_zero_iff.mpr fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)).symm

theorem crt_error (Q A : Finset ℕ) (N : ℕ) (hp : ∀ p ∈ Q, Nat.Prime p) :
    |(((Ioc N (2*N)).filter fun n => ∀ p ∈ Q, ∃ a ∈ A, p ∣ n+a).card : ℝ)
       - (N:ℝ) * ∏ p ∈ Q, ((A.image (· % p)).card : ℝ) / p| ≤ ∏ p ∈ Q, (p:ℝ) := by
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using crt_error_sum Q A N hp
#print axioms crt_error
end Gaps.Overlap

