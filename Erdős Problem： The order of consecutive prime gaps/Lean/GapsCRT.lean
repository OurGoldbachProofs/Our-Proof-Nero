import GapsSteps
open Filter
namespace Gaps
variable {K : ℕ}

/-- Exclude each unwanted shift by prescribing a fresh prime congruence.
The modulus is allowed to grow with the fixed tuple. -/
theorem exclude_finset (H : Fin K → ℕ) (S : Finset ℕ)
    (away : ∀ t ∈ S, ∀ i, H i ≠ t) :
    ∃ A b : ℕ, 0 < A ∧ (∀ i, Nat.Coprime (b + H i) A) ∧
      ∀ t ∈ S, ∃ q, Nat.Prime q ∧ q ∣ A ∧ q ∣ b + t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,one_pos,fun _ => Nat.coprime_one_right _,by simp⟩
  | @insert t S _ ih =>
    obtain ⟨A,b,ha,co,marks⟩ := ih (fun u hu => away u (Finset.mem_insert_of_mem hu))
    obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (A+t+Finset.univ.sup H+1)
    have cop : A.Coprime q := Nat.coprime_comm.mp
      (prime.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd ha hd; omega)
    obtain ⟨r,hb,ht⟩ := Nat.chineseRemainder cop b (q-t)
    have div : q ∣ r + t := by
      apply (Nat.ModEq.dvd_iff (ht.add_right t) (dvd_refl _)).mpr
      rw [Nat.sub_add_cancel (by omega : t ≤ q)]
    refine ⟨A*q,r,Nat.mul_pos ha prime.pos,fun i => Nat.Coprime.mul_right ?_ ?_,?_⟩
    · apply Nat.coprime_of_dvd
      intro p hp hr hd
      exact (hp.coprime_iff_not_dvd.mp (hp.coprime_iff_not_dvd.mpr
        (fun h => hp.not_dvd_one (by
          rw [← (co i).gcd_eq_one]
          exact Nat.dvd_gcd h hd)))) (((hb.add_right (H i)).dvd_iff hd).mp hr)
    · apply Nat.coprime_comm.mp
      apply prime.coprime_iff_not_dvd.mpr
      intro hi
      have eq := Nat.ModEq.add_left_cancel (Nat.ModEq.refl r)
        ((Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
      have bound : H i ≤ Finset.univ.sup H := Finset.le_sup (f := H) (Finset.mem_univ _)
      exact away t (Finset.mem_insert_self _ _) i (eq.eq_of_lt_of_lt (by omega) (by omega))
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨q,prime,dvd_mul_left q _,div⟩
      · obtain ⟨p,hp,hd,hm⟩ := marks _ hu
        exact ⟨p,hp,dvd_mul_of_dvd_left hd _,((hb.add_right u).dvd_iff hd).mpr hm⟩

theorem fixed_class (H : Fin K → ℕ) :
    ∃ A b : ℕ, 0 < A ∧ (∀ i, Nat.Coprime (b + H i) A) ∧
      ∀ n : ℕ, A < n → n ≡ b [MOD A] → Clean H n := by
  classical
  let S := (Finset.range (Finset.univ.sup H + 1)).filter fun t => ∀ i, H i ≠ t
  obtain ⟨A,b,ha,co,marks⟩ := exclude_finset H S (fun t ht => (Finset.mem_filter.mp ht).2)
  refine ⟨A,b,ha,co,?_⟩
  intro n hn eq t lt pt
  by_contra! bad
  obtain ⟨p,hp,hd,hm⟩ := marks t (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),bad⟩)
  have bound := Nat.le_of_dvd ha hd
  rcases pt.eq_one_or_self_of_dvd p (((eq.add_right t).dvd_iff hd).mpr hm) with h|h
  · exact hp.ne_one h
  · omega

def ClassMoments (m K : ℕ) := ∀ H : Fin K → ℕ, StrictMono H → Admissible H →
  ∀ A b : ℕ, 0 < A → (∀ i, Nat.Coprime (b + H i) A) →
  ∀ᶠ N : ℕ in atTop, ∃ w, Moments m N H w ∧
    ∀ n ∈ Finset.Ioc N (2*N), 0 < w n → n ≡ b [MOD A]

theorem ClassMoments.fixed {m : ℕ} (h : ClassMoments m K) : FixedMoments m K := by
  intro H inc adm
  obtain ⟨A,b,ha,co,clean⟩ := fixed_class H
  filter_upwards [h H inc adm A b ha co, eventually_ge_atTop A] with N hw le
  obtain ⟨w,hw,support⟩ := hw
  exact ⟨w,hw,fun n hn hpos =>
    clean n (lt_of_le_of_lt le (Finset.mem_Ioc.mp hn).1) (support n hn hpos)⟩

#print axioms ClassMoments.fixed
end Gaps
