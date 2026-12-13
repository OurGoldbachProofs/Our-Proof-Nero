import Mathlib
open Finset
namespace Gaps.Sieve
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] {p : ℕ}

def localValue (p : ℕ) (h : ι → β) (i : ι) (x : β) : ℝ :=
  if h i = x then -1 else ((p:ℝ)-1)⁻¹

def localSum (p : ℕ) (h : ι → β) (V : Finset β) (S T : Finset ι) : ℝ :=
  ∑ x ∈ V, (∏ i ∈ S, localValue p h i x) * ∏ i ∈ T, localValue p h i x

private theorem local_sum_one {V : Finset β} {x : β} (hx : x ∈ V)
    {a z v d : ℝ} (ha : 0 ≤ a) (hsize : (V.card:ℝ) ≤ p)
    (hl : (p:ℝ)-1 ≤ V.card) (hz : |d-z| ≤ a) (eq : v + ((p:ℝ)-1)*z = p*d) :
    |(∑ y ∈ V, if x = y then v else z) - (V.card:ℝ)*d| ≤ 6*a := by
  have e : (∑ y ∈ V, if x = y then v else z) - (V.card:ℝ)*d =
      ((p:ℝ)-V.card)*(d-z) := by
    have u : (∑ y ∈ V, if x = y then v else z) =
        ∑ y ∈ V, (z + if x = y then v-z else 0) := by
      apply sum_congr rfl
      intro y _
      split <;> ring
    rw [u,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hx]
    linarith
  rw [e,abs_mul,abs_of_nonneg (sub_nonneg.mpr hsize)]
  nlinarith [abs_nonneg (d-z)]

private theorem local_sum_two {V : Finset β} {h : ι → β} (hi : Function.Injective h)
    (hv : ∀ i, h i ∈ V) (hsize : (V.card:ℝ) ≤ p)
    (S T : Finset ι) (big : 1 < (S ∪ T).card)
    {a : ℝ} (ea : a = ((p:ℝ)-1)⁻¹) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pa : p*a = 1+a) :
    |localSum p h V S T - V.card * (if S=T then a^S.card else 0)| ≤ 6*a := by
  obtain ⟨i,hi',j,hj,ne⟩ := one_lt_card.mp big
  have js : j ∈ (S ∪ T).erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have hb : (V.card:ℝ) * a^2 ≤ 2*a := by
    calc
      _ ≤ (p:ℝ) * a^2 := by gcongr
      _ = (1+a)*a := by rw [← pa]; ring
      _ ≤ _ := by nlinarith
  have bound : |localSum p h V S T| ≤ 4*a := by
    unfold localSum
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ x ∈ V, (a^2 + (if h i = x then a else 0) + (if h j = x then a else 0)) := by
        apply sum_le_sum
        intro x _
        have short (U : Finset ι) : |∏ k ∈ U, localValue p h k x| ≤ 1 := by
          rw [Finset.abs_prod]
          induction U using Finset.induction_on with
          | empty => simp
          | @insert k U hk ih =>
            rw [prod_insert hk]
            apply (mul_le_of_le_one_right (abs_nonneg _) ih).trans
            unfold localValue
            rw [← ea]
            split <;> simp [abs_of_nonneg ha, ha']
        have two : |localValue p h j x| * |localValue p h i x| ≤
            a^2 + (if h i = x then a else 0) + (if h j = x then a else 0) := by
          unfold localValue
          rw [← ea]
          by_cases ei : h i = x
          · have ej : h j ≠ x := fun ej => ne (hi (ei.trans ej.symm))
            simp [ei,ej,abs_of_nonneg ha]
            <;> nlinarith
          · by_cases ej : h j = x <;> simp [ei,ej,abs_of_nonneg ha] <;> nlinarith
        rw [← prod_union_inter, ← prod_erase_mul _ _ hi', ← prod_erase_mul _ _ js,
          abs_mul, abs_mul, abs_mul]
        apply le_trans _ two
        exact (mul_le_of_le_one_right (by positivity) (short _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (short _))
            (abs_nonneg _))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
          sum_ite_eq,ite_eq_left (hv i),sum_ite_eq,ite_eq_left (hv j)]
        linarith
  apply (abs_sub _ _).trans
  have hd : |(V.card:ℝ)*(if S=T then a^S.card else 0)| ≤ 2*a := by
    split
    · next hst =>
      subst T
      rw [union_idempotent] at big
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' big)
        (Nat.cast_nonneg _)).trans hb
    · simp; linarith
  linarith

theorem localSum_bound {V : Finset β} {h : ι → β} (hp : 2 < p) (hi : Function.Injective h)
    (hv : ∀ i, h i ∈ V) (size : V.card ≤ p) (low : p ≤ V.card + 1)
    (S T : Finset ι) :
    |localSum p h V S T / V.card - if S=T then (((p:ℝ)-1)⁻¹)^S.card else 0| ≤ 32 / (p:ℝ)^2 := by
  let a := ((p:ℝ)-1)⁻¹
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  have hsize : (V.card:ℝ) ≤ p := by exact_mod_cast size
  have hl : (p:ℝ)-1 ≤ V.card := by
    rw [sub_le_iff_le_add]; exact_mod_cast low
  have positive : (0:ℝ) < V.card := by linarith
  have ap : ((p:ℝ)-1)*a = 1 := mul_inv_cancel₀ (by linarith)
  have ha : 0 ≤ a := inv_nonneg.mpr (by linarith)
  have ha' : a ≤ 1 := by nlinarith
  have pa : p*a = 1+a := by linarith
  rw [div_sub' positive.ne',abs_div,abs_of_pos positive]
  apply le_trans (b := 6*a / (V.card:ℝ))
  · apply div_le_div_of_nonneg_right _ positive.le
    by_cases big : 1 < (S ∪ T).card
    · exact local_sum_two hi hv hsize S T big rfl ha ha' pa
    by_cases empty : S ∪ T = ∅
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp empty
      simp [localSum]; linarith
    obtain ⟨i,h⟩ := card_eq_one.mp (show (S ∪ T).card = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
    have cases (A : Finset ι) (sub : A ⊆ S ∪ T) : A = ∅ ∨ A = {i} := by
      rw [h] at sub
      by_cases m : i ∈ A
      · exact Or.inr (Subset.antisymm sub (singleton_subset_iff.mpr m))
      · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun j hj =>
          m ((mem_singleton.mp (sub hj)) ▸ hj))
    have one := local_sum_one (hv i) ha hsize hl (z := a) (d := 0) (v := -1)
      (by simp [abs_of_nonneg ha]) (by linarith)
    have both := local_sum_one (hv i) ha hsize hl (z := a^2) (d := a) (v := 1)
      (by rw [abs_of_nonneg (by nlinarith : 0 ≤ a-a^2)]; nlinarith) (by nlinarith)
    have cS := cases S subset_union_left
    have cT := cases T subset_union_right
    rcases cS with rfl|rfl <;> rcases cT with rfl|rfl
    · simp at empty
    · simpa [localSum,localValue,a] using one
    · simpa [localSum,localValue,a] using one
    · simpa [localSum,localValue,a,← sq,ite_pow] using both
  · rw [div_le_div_iff₀ positive (by positivity)]
    calc
      _ = 6*(1+a)*p := by rw [← pa]; ring
      _ ≤ 32*(V.card:ℝ) := by nlinarith

def locEntry (h : ι → Fin p) (i : ι) (x : Fin p) : ℝ := localValue p h i x
def locMean (h : ι → Fin p) (u : Finset (Fin p)) (S T : Finset ι) : ℝ :=
  localSum p h (univ \ u) S T / ((p:ℝ)-u.card)
variable {h : ι → Fin p} {u : Finset (Fin p)}

theorem locMean_bound (hp : 2 < p) (hi : Function.Injective h)
    (hu : u.card ≤ 1) (disj : ∀ i, h i ∉ u) (S T : Finset ι) :
    |locMean h u S T - if S=T then (((p:ℝ)-1)⁻¹)^S.card else 0| ≤ 32 / (p:ℝ)^2 := by
  have e : (univ \ u).card = p-u.card := by simp [card_sdiff_of_subset]
  unfold locMean
  have ec : ((univ \ u).card:ℝ) = p-(u.card:ℝ) := by
    rw [e,Nat.cast_sub (by omega : u.card ≤ p)]
  rw [← ec]
  exact localSum_bound hp hi (by simp [disj]) (by omega) (by omega) S T

theorem locMean_empty (hp : 2 < p) (hu : u.card ≤ 1) : locMean h u ∅ ∅ = 1 := by
  have e : (univ \ u).card = p-u.card := by simp [card_sdiff_of_subset]
  have hpos : (0:ℝ) < p-(u.card:ℝ) := sub_pos.mpr (by exact_mod_cast (show u.card < p by omega))
  simp [locMean,localSum,e,Nat.cast_sub (by omega : u.card ≤ p),hpos.ne']
#print axioms locMean_bound
end
end Gaps.Sieve
