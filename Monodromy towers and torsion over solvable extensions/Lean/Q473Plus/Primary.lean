import Q473Plus.Filtered

namespace Q473Plus
variable {A : Type*} [AddCommGroup A]

def primaryPart (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A :=
  AddCommGroup.primaryComponent A p

theorem primeWitness {x : A} {p : ℕ} (hp : p.Prime) (hd : p ∣ addOrderOf x)
    (hx : 0 < addOrderOf x) : ∃ y : A, p • y = 0 ∧ y ≠ 0 := by
  refine ⟨(addOrderOf x / p) • x, ?_, ?_⟩
  · rw [← mul_smul, Nat.mul_div_cancel' hd, addOrderOf_nsmul_eq_zero]
  · intro he
    have h := addOrderOf_dvd_of_nsmul_eq_zero he
    exact (Nat.not_le_of_gt (Nat.div_lt_self hx hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos) h)

theorem separatePrimary {p : ℕ} (hp : p.Prime) {x : A}
    (hx : x ∈ primaryPart A p) {n : ℕ} (hn : ¬ p ∣ n)
    (he : n • x = 0) : x = 0 := by
  obtain ⟨k, hk⟩ := hx
  have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left k
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hk)
    (addOrderOf_dvd_of_nsmul_eq_zero he)
  rw [hcop.gcd_eq_one] at hd
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)

theorem killRest {P : Type*} (prime : P → ℕ) (hp : ∀ i, (prime i).Prime)
    (inj : Function.Injective prime) (x : ∀ i, primaryPart A (prime i))
    (i : P) (s : Finset P) (hi : i ∉ s) :
    ∃ n : ℕ, ¬ prime i ∣ n ∧ n • (∑ j ∈ s, (x j).val) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (hp i).not_dvd_one, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨hne, hs⟩ := hi
    obtain ⟨m, hm, hkill⟩ := ih hs
    obtain ⟨k, hk⟩ := (x j).property
    refine ⟨prime j ^ k * m, ?_, ?_⟩
    · intro hd
      rcases (hp i).dvd_mul.mp hd with hd | hd
      · exact hne (inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp
          ((hp i).dvd_of_dvd_pow hd)))
      · exact hm hd
    · rw [Finset.sum_insert hj, smul_add, mul_smul, mul_smul,
        smul_comm (prime j ^ k) m, hk, hkill, smul_zero, smul_zero, add_zero]

end Q473Plus

namespace Q473Plus
variable {A : Type*} [AddCommGroup A] {P : Type*} [Fintype P]
variable (prime : P → ℕ)

def primarySum : (∀ i, primaryPart A (prime i)) →+ A :=
  AddMonoidHom.mk' (fun x => ∑ i, (x i).val) (by
    intro x y
    simp [Finset.sum_add_distrib])

theorem detectComponent (hp : ∀ i, (prime i).Prime) (inj : Function.Injective prime)
    (x : ∀ i, primaryPart A (prime i)) (F : AddSubgroup A)
    (hs : primarySum prime x ∈ F) (i : P) : (x i).val ∈ F := by
  classical
  obtain ⟨n, hn, hz⟩ := killRest prime hp inj x i
    (Finset.univ.erase i) (Finset.notMem_erase i _)
  have h : n • (x i).val ∈ F := by
    have h' := F.nsmul_mem hs n
    change n • (∑ j, (x j).val) ∈ F at h'
    rw [← Finset.add_sum_erase _ (fun j => (x j).val) (Finset.mem_univ i),
      smul_add, hz, add_zero] at h'
    exact h'
  let q := QuotientAddGroup.mk' F
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q (x i).val = 0
  refine separatePrimary (hp i) ?_ hn ?_
  · obtain ⟨k,hk⟩ := (x i).property
    exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  · rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h

end Q473Plus
