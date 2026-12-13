import SymSieveBoxDef
import GapsOverlapMertens

open Finset
namespace SymPrime.Sieve

private theorem local_single {α : Type*} {s : Finset α} {f : α → ℝ}
    (ge : ∀ a ∈ s, 1 ≤ f a) {a : α} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← mul_prod_erase _ f ha]
  exact le_mul_of_one_le_right (zero_le_one.trans (ge _ ha))
    (one_le_prod₀ fun i hi => ge i (mem_of_mem_erase hi))

private theorem local_subset {α : Type*} {s t : Finset α} {f : α → ℝ}
    (sub : s ⊆ t) (ge : ∀ a ∈ t, 1 ≤ f a) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← prod_sdiff sub]
  exact le_mul_of_one_le_left
    (zero_le_one.trans (one_le_prod₀ fun i hi => ge i (sub hi)))
    (one_le_prod₀ fun i hi => ge i ((mem_sdiff.mp hi).1))

private theorem local_div {p : ℕ} (h : (1 : ℝ) < p) : 1 / (p : ℝ) < 1 := by
  simpa using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h

private theorem local_bernoulli {p : ℕ} (hp : p.Prime) (n : ℕ) :
    1 - (n : ℝ) / p ≤ (1 - 1 / (p : ℝ)) ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h := one_add_mul_le_pow (a := -(1 / (p:ℝ)))
    (by linarith [local_div hp1]) n
  rw [← sub_eq_add_neg] at h
  convert h using 1
  ring

private theorem local_bad {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    1 ≤ (1 - 1/(p : ℝ)) ^ n * (1 + ((n : ℝ) * (n+1))/p) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h : (n : ℝ) + 1 ≤ p := by exact_mod_cast hn
  apply le_trans _ (mul_le_mul_of_nonneg_right (local_bernoulli hp n)
    (show (0 : ℝ) ≤ 1 + ((n : ℝ) * (n+1))/p by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr h)]

private noncomputable def localFactor (C : ℝ) (p d : ℕ) : ℝ :=
  if p ∈ d.primeFactors then 1 + C / p else 1

private theorem factor_ge {C : ℝ} (hc : 0 ≤ C) (p d : ℕ) : 1 ≤ localFactor C p d := by
  unfold localFactor
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

private theorem local_correction {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f)
    {p : ℕ} (hp : p.Prime) (hn : n < p) :
    1 - (((univ.image f).image (· % p)).card : ℝ) / p ≤
      (1 - 1 / (p : ℝ)) ^ n *
        ∏ i : Fin n, ∏ j ∈ Ioi i, localFactor ((n:ℝ) * (n+1)) p (f j - f i) := by
  have hge (i j : Fin n) : 1 ≤ localFactor ((n:ℝ) * (n+1)) p (f j - f i) :=
    factor_ge (by positivity) _ _
  have hn0 : 0 ≤ (1 - 1 / (p : ℝ)) ^ n := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact pow_nonneg (sub_nonneg.mpr (local_div hp1).le) _
  by_cases h : Function.Injective (fun i => f i % p)
  · rw [image_image,card_image_of_injective _ (show Function.Injective ((fun x => x % p) ∘ f) from h),card_univ,Fintype.card_fin]
    exact (local_bernoulli hp n).trans (le_mul_of_one_le_right hn0
      (one_le_prod₀ fun i _ => one_le_prod₀ fun j _ => hge i j))
  · have coll : ∃ i j : Fin n, i < j ∧ f i % p = f j % p := by
      unfold Function.Injective at h
      push Not at h
      obtain ⟨i,j,eq,ne⟩ := h
      rcases ne.lt_or_gt with lt|gt
      · exact ⟨i,j,lt,eq⟩
      · exact ⟨j,i,gt,eq.symm⟩
    obtain ⟨i,j,lt,eq⟩ := coll
    have hd : p ∈ (f j - f i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' (hf lt).le).mp eq,
        (Nat.sub_pos_of_lt (hf lt)).ne'⟩
    apply le_trans (sub_le_self _ (by positivity))
    apply (local_bad hp hn).trans
    apply mul_le_mul_of_nonneg_left _ hn0
    apply le_trans _ (local_single (fun i _ => one_le_prod₀ fun j _ => hge i j) (mem_univ i))
    apply le_trans _ (local_single (fun j _ => hge i j) (mem_Ioi.mpr lt))
    simp [localFactor, hd]

private theorem local_base (z n : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ (z+1).primesBelow.filter (fun p => n < p), (1 - 1 / (p : ℝ))) ≤
      (∏ _p ∈ (n+1).primesBelow, (2:ℝ)) * (1 / Real.log z) := by
  rw [prod_filter]
  calc
    _ ≤ ∏ p ∈ (z+1).primesBelow, (if p ≤ n then (2:ℝ) else 1) * (1 - 1 / (p:ℝ)) := by
      apply prod_le_prod₀
      · intro p hp
        have hp1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
        split
        · exact sub_nonneg.mpr (local_div hp1).le
        · exact zero_le_one
      · intro p hp
        by_cases h : n < p
        · simp [h,h.not_ge]
        · simp only [h,ite_false, le_of_not_gt h,ite_true]
          have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          have hpos : (0:ℝ) < p := by linarith
          field_simp
          linarith
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter]
      apply mul_le_mul _ (Gaps.Overlap.primeProd z hz) _ (by positivity)
      · apply local_subset _ (fun _ _ => by norm_num)
        intro p hp
        obtain ⟨hp,le⟩ := mem_filter.mp hp
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le le,Nat.prime_of_mem_primesBelow hp⟩
      · apply prod_nonneg
        intro p hp
        have hp1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
        exact sub_nonneg.mpr (local_div hp1).le

private theorem factor_product {C : ℝ} (hc : 0 ≤ C) (P : Finset ℕ) (d : ℕ) :
    (∏ p ∈ P, localFactor C p d) ≤ collision C d := by
  unfold collision localFactor
  rw [← prod_filter]
  exact local_subset (fun p hp => (mem_filter.mp hp).2)
    (fun p _ => le_add_of_nonneg_right (by positivity))

private theorem correction_product {n : ℕ} (f : Fin n → ℕ) {C : ℝ} (hc : 0 ≤ C)
    (P : Finset ℕ) :
    (∏ p ∈ P, ∏ i : Fin n, ∏ j ∈ Ioi i, localFactor C p (f j - f i)) ≤
      ∏ i : Fin n, ∏ j ∈ Ioi i, collision C (f j - f i) := by
  rw [prod_comm]
  apply prod_le_prod₀
  · intro i _
    exact prod_nonneg fun p _ => prod_nonneg fun j _ => zero_le_one.trans (factor_ge hc _ _)
  · intro i _
    rw [prod_comm]
    exact prod_le_prod₀ (fun j _ => prod_nonneg fun p _ => zero_le_one.trans (factor_ge hc _ _))
      (fun j _ => factor_product hc P _)

private theorem local_general (n : ℕ) (f : Fin n → ℕ) (hf : StrictMono f)
    (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ (z+1).primesBelow.filter (fun p => n < p),
      (1 - (((univ.image f).image (· % p)).card : ℝ) / p)) ≤
      ((∏ _p ∈ (n+1).primesBelow, (2:ℝ)) ^ n * (1 / Real.log z) ^ n) *
      ∏ i : Fin n, ∏ j ∈ Ioi i, collision ((n:ℝ) * (n+1)) (f j - f i) := by
  let P := (z+1).primesBelow.filter (fun p => n < p)
  have pos : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  calc
    _ ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) ^ n *
        ∏ i : Fin n, ∏ j ∈ Ioi i, localFactor ((n:ℝ) * (n+1)) p (f j - f i) := by
      refine prod_le_prod₀ ?_ (fun p hp =>
        local_correction f hf (Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1)
          (mem_filter.mp hp).2)
      intro p hp
      have hp' := (mem_filter.mp hp).2
      have pp : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow
        (mem_filter.mp hp).1).pos
      apply sub_nonneg.mpr
      rw [div_le_iff₀ pp, one_mul]
      norm_cast
      calc
        _ ≤ (univ.image f).card := card_image_le
        _ ≤ (univ : Finset (Fin n)).card := card_image_le
        _ ≤ p := by simpa using hp'.le
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_pow, ← mul_pow]
      apply mul_le_mul _ (correction_product f (by positivity) P) _ (by positivity)
      · apply pow_le_pow_left₀ _ (local_base z n hz)
        exact prod_nonneg fun p hp => sub_nonneg.mpr
          (local_div (by exact_mod_cast (Nat.prime_of_mem_primesBelow
            (mem_filter.mp hp).1).one_lt)).le
      · apply prod_nonneg
        intro p _
        apply prod_nonneg
        intro i _
        exact prod_nonneg fun j _ => zero_le_one.trans (factor_ge (by positivity) _ _)

theorem local_product (r : ℕ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ h : Fin r → ℕ,
      StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ) → ∀ z : ℕ, 2 ≤ z →
      (∏ p ∈ (z+1).primesBelow.filter (fun p => r+1 < p),
        (1 - (((univ.image (Fin.cons 0 h : Fin (r+1) → ℕ)).image (· % p)).card : ℝ) / p)) ≤
      K * (1 / Real.log z) ^ (r+1) * boxWeight C h := by
  refine ⟨(∏ _p ∈ (r+1+1).primesBelow, (2:ℝ)) ^ (r+1),
    ((r+1 : ℕ) : ℝ) * (((r+1 : ℕ) : ℝ) + 1), by positivity, by positivity,?_⟩
  intro h hf z hz
  exact local_general _ _ hf z hz

#print axioms local_product
end SymPrime.Sieve


