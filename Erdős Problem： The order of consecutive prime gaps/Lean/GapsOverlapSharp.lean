import GapsOverlap
import GapsMeanLower

open Finset Filter
namespace Gaps.Overlap
private theorem absorb (K : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (A P : Finset ℕ) (n : ℕ), A.card ≤ 2*K →
    (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ n+a) →
    singular P A + 1 ≤ L * singular P A := by
  choose c pos low using singular_lower
  let t := ∑ d ∈ range (2*K+1), (c d)⁻¹
  have nn : 0 ≤ t := sum_nonneg fun d _ => (inv_pos.mpr (pos d)).le
  refine ⟨1+t,by positivity,?_⟩
  intro A P n card pr good
  have min : c A.card ≤ singular P A := by
    apply low A.card P A pr rfl
    intro p hp
    by_contra! big
    let : NeZero p := ⟨(pr p hp).ne_zero⟩
    have full : A.image (· % p) = range p := by
      apply eq_of_subset_of_card_le _ (by simpa using big)
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ (pr p hp).pos)
    have mem : (-(n:ZMod p)).val ∈ A.image (· % p) := by
      rw [full]
      exact mem_range.mpr (ZMod.val_lt _)
    obtain ⟨a,ha,e⟩ := mem_image.mp mem
    rw [← ZMod.val_natCast, (ZMod.val_injective p).eq_iff] at e
    apply good p hp a ha
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,e,add_neg_cancel]
  have inv : (c A.card)⁻¹ ≤ t := single_le_sum (f := fun i => (c i)⁻¹)
    (fun i _ => (inv_pos.mpr (pos i)).le) (mem_range.mpr (by omega))
  rw [add_mul,one_mul]
  exact add_le_add le_rfl ((inv_mul_cancel₀ (pos A.card).ne').symm.le.trans
    (mul_le_mul inv min (pos _).le nn))

private theorem remove_error {P A : Finset ℕ} {N d : ℕ} {L C : ℝ}
    (pr : ∀ p ∈ P, Nat.Prime p)
    (pos : 0 < C) (pl : 0 < L)
    (f : ℕ → ℝ) (rough : ∀ n ∈ Ioc N (2*N), 0 < f n →
      singular P A + 1 ≤ L * singular P A)
    (bound : ∑ n ∈ Ioc N (2*N), f n ≤ C*N*(singular P A+1)/Real.log N ^ d) :
    ∑ n ∈ Ioc N (2*N), f n ≤ C*L*N*singular P A / Real.log N ^ d := by
  by_cases ok : ∃ n ∈ Ioc N (2*N), 0 < f n
  · obtain ⟨n,hn,h⟩ := ok
    apply bound.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert mul_le_mul_of_nonneg_left (rough n hn h) (show 0 ≤ C * N by positivity) using 1
    ring
  · push Not at ok
    have := singular_nonneg _ A pr
    exact (sum_nonpos ok).trans (by positivity)

theorem estimates_sharp (K : ℕ) (hK : 1 ≤ K) (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧ z ≤ N ∧
    Real.log z ≤ c*Real.log N ∧
    ∀ w : Finset ℕ → ℕ → ℝ, ∀ H H' : Finset ℕ, H.card = K → H'.card = K →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H n ∧ w H n ≤ B ∧
      (0 < w H n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H, ¬ p ∣ n+a)) →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H' n ∧ w H' n ≤ B ∧
      (0 < w H' n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H', ¬ p ∣ n+a)) →
    (∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * (singular (z+1).primesBelow (H ∪ H') ) / Real.log N ^ (H ∪ H').card) ∧
    ∀ t : ℕ, t ∉ H → ∑ n ∈ Ioc N (2*N), (if Nat.Prime (n+t) then w H n else 0) ≤
      C * N * (singular (z+1).primesBelow (insert t H) ) / Real.log N ^ (K+1) := by
  obtain ⟨L,pl,low⟩ := absorb K
  obtain ⟨C,pc,h⟩ := estimates K hK B c hB hc
  refine ⟨C*L,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N ev hN
  obtain ⟨z,hz,zN,logz,f⟩ := ev
  refine ⟨z,hz,zN,logz,?_⟩
  intro w H H' h h' r s
  obtain ⟨pair,extra⟩ := f w H H' h h' r s
  have pr : ∀ p ∈ (z+1).primesBelow, Nat.Prime p := fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have ln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  constructor
  · refine remove_error pr pc pl _ ?_ pair
    intro n hn pos
    refine low _ _ n ((card_union_le H H').trans (by omega)) pr ?_
    intro p hp a ha
    obtain ⟨u,v⟩ := (mul_pos_iff.mp pos).resolve_right (fun neg => (not_lt.mpr (r n hn).1) neg.1)
    exact (mem_union.mp ha).elim ((r n hn).2.2 u p hp a) ((s n hn).2.2 v p hp a)
  · intro t ht
    refine remove_error pr pc pl _ ?_ (extra t ht)
    intro n hn pos
    split at pos
    · next pp =>
      refine low _ _ n (by rw [card_insert_of_notMem ht,h]; omega) pr ?_
      intro p hp a ha
      rcases mem_insert.mp ha with rfl|ha
      · intro div
        have eq := (Nat.prime_dvd_prime_iff_eq (pr p hp) pp).mp div
        have := (Nat.mem_primesBelow.mp hp).1
        have := (mem_Ioc.mp hn).1
        omega
      · exact (r n hn).2.2 pos p hp a ha
    · exact False.elim (lt_irrefl _ pos)
#print axioms estimates_sharp

theorem restrict_singular {W z y : ℕ} {A : Finset ℕ}
    (cover : ∀ p : ℕ, Nat.Prime p → p ≤ y → p ∣ W)
    (div : W ∣ ∏ p ∈ (z+1).primesBelow, p) (small : ∀ a ∈ A, a ≤ y) :
    singular (z+1).primesBelow A ≤ singular W.primeFactors A := by
  let P := (z+1).primesBelow
  have pr : ∀ p ∈ P, Nat.Prime p := fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have nz : W ≠ 0 := ne_zero_of_dvd_ne_zero (prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero) div
  have sub : W.primeFactors ⊆ P := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∈ (∏ q ∈ P, q).primeFactors := Nat.mem_primeFactors.mpr
      ⟨prime,(Nat.dvd_of_mem_primeFactors hp).trans div,prod_ne_zero_iff.mpr fun q hq => (pr q hq).ne_zero⟩
    rwa [Nat.primeFactors_prod pr] at hpm
  have top : singular (P \ W.primeFactors) A ≤ 1 := by
    refine prod_le_one₀ (fun p hp => singular_factor_nonneg A (pr p (mem_sdiff.mp hp).1)) ?_
    intro p hp
    obtain ⟨mem,notmem⟩ := mem_sdiff.mp hp
    have prime := pr p mem
    have gt : y < p := lt_of_not_ge fun h => notmem (Nat.mem_primeFactors.mpr ⟨prime,cover p prime h,nz⟩)
    have inj : Set.InjOn (fun a : ℕ => a % p) ↑A := by
      intro a ha b hb e
      simpa [Nat.mod_eq_of_lt ((small a ha).trans_lt gt),
        Nat.mod_eq_of_lt ((small b hb).trans_lt gt)] using e
    have pos : 1 < (p:ℝ) := by exact_mod_cast prime.one_lt
    have e : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr pos)
    rw [card_image_of_injOn inj,← div_eq_mul_inv,div_le_one (pow_pos e _)]
    have a := one_add_mul_le_pow (show -2 ≤ -(1/(p:ℝ)) by linarith) A.card
    rw [← sub_eq_add_neg] at a
    simpa only [div_eq_mul_inv, one_mul, mul_neg, sub_eq_add_neg] using a
  have eq : singular (P \ W.primeFactors) A * singular W.primeFactors A = singular P A := by
    unfold singular
    exact prod_sdiff sub
  exact eq.symm.le.trans (mul_le_of_le_one_left
    (singular_nonneg _ A (fun p hp => pr p (sub hp))) top)

theorem estimates_modulus (K : ℕ) (hK : 1 ≤ K) (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧ z ≤ N ∧
    Real.log z ≤ c*Real.log N ∧
    ∀ W y : ℕ, (∀ p : ℕ, Nat.Prime p → p ≤ y → p ∣ W) →
    W ∣ (∏ p ∈ (z+1).primesBelow, p) →
    ∀ w : Finset ℕ → ℕ → ℝ, ∀ H H' : Finset ℕ, H.card = K → H'.card = K →
    (∀ a ∈ H, a ≤ y) → (∀ a ∈ H', a ≤ y) →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H n ∧ w H n ≤ B ∧
      (0 < w H n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H, ¬ p ∣ n+a)) →
    (∀ n ∈ Ioc N (2*N), 0 ≤ w H' n ∧ w H' n ≤ B ∧
      (0 < w H' n → ∀ p ∈ (z+1).primesBelow, ∀ a ∈ H', ¬ p ∣ n+a)) →
    (∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * (singular W.primeFactors (H ∪ H') ) / Real.log N ^ (H ∪ H').card) ∧
    ∀ t : ℕ, t ≤ y → t ∉ H → ∑ n ∈ Ioc N (2*N), (if Nat.Prime (n+t) then w H n else 0) ≤
      C * N * (singular W.primeFactors (insert t H) ) / Real.log N ^ (K+1) := by
  obtain ⟨C,pc,h⟩ := estimates_sharp K hK B c hB hc
  refine ⟨C,pc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N ev hN
  obtain ⟨z,hz,zN,logz,f⟩ := ev
  refine ⟨z,hz,zN,logz,?_⟩
  intro W y cover div w H H' h h' small small' r s
  obtain ⟨pair,extra⟩ := f w H H' h h' r s
  have ln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  constructor
  · apply pair.trans
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (restrict_singular cover div ?_) (by positivity)) (by positivity)
    exact fun a ha => (mem_union.mp ha).elim (small a) (small' a)
  · intro t ty ht
    apply (extra t ht).trans
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (restrict_singular cover div ?_) (by positivity)) (by positivity)
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ty
    · exact small a ha
#print axioms estimates_modulus
end Gaps.Overlap
