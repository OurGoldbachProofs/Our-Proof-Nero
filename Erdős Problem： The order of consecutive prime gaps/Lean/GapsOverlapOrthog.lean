import GapsOverlapTensor
open Finset
namespace Gaps.Overlap
noncomputable section

def q (A : Finset ℕ) (p : ℕ) : ℝ := ((A.image (· % p)).card : ℝ) / p
def odds (A : Finset ℕ) (p : ℕ) := q A p / (1-q A p)
def term (A S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, if ∃ a ∈ A, p ∣ n+a then (-1:ℝ) else odds A p

private theorem local_bound (A : Finset ℕ) {p : ℕ} (hp : Nat.Prime p)
    (lt : (A.image (· % p)).card < p) :
    q A p < 1 ∧ 0 ≤ odds A p ∧ odds A p ≤ (p:ℝ) - 1 := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h : q A p < 1 := (div_lt_one pos).mpr (by exact_mod_cast lt)
  have a : ((A.image (· % p)).card : ℝ) + 1 ≤ p := by exact_mod_cast lt
  refine ⟨h, div_nonneg (by unfold q; positivity) (by linarith), (div_le_iff₀ (by linarith : 0 < 1 - q A p)).mpr ?_⟩
  unfold q
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left a pos.le]

private theorem local_err {x p : ℝ} (h : 2 ≤ p) (a : 0 ≤ x) (b : x ≤ p - 1) :
    |x| + |-1-x| * p ≤ p^3 ∧ |x*x| + |(-1)*(-1)-x*x| * p ≤ p^3 := by
  have c : x*x ≤ (p-1)^2 := by nlinarith
  have d : 0 ≤ p := by linarith
  have e := mul_le_mul_of_nonneg_right c d
  have f := mul_le_mul_of_nonneg_right b d
  rw [abs_of_nonneg a, abs_of_nonpos (by linarith : -1-x ≤ 0), abs_of_nonneg (mul_nonneg a a)]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg p)]
  · rw [abs_eq_max_neg]
    rcases le_total (-( -1 * -1 - x*x)) (-1 * -1 - x*x) with u|u
    · rw [max_eq_left u]; nlinarith
    · rw [max_eq_right u]; nlinarith

private theorem local_main {x : ℝ} (h : x < 1) :
    let a := x/(1-x)
    a+(-1-a)*x = 0 ∧ a*a+((-1)*(-1)-a*a)*x = a := by
  have := sub_pos.mpr h
  dsimp
  constructor <;> field_simp <;> ring

theorem orthog (P A S T : Finset ℕ) (N X D : ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (lt : ∀ p ∈ P, (A.image (· % p)).card < p) (hs : S ⊆ P) (ht : T ⊆ P)
    (ds : (∏ p ∈ S, p) ≤ D) (dt : (∏ p ∈ T, p) ≤ D) :
    ∑ n ∈ Ioc N (N+X), term A S n * term A T n ≤
      (if S = T then (X:ℝ) * ∏ p ∈ S, odds A p else 0) + (D:ℝ)^6 := by
  let r := fun p : ℕ => if p ∈ S ∩ T then (-1:ℝ)*(-1) else -1
  let s := fun p : ℕ => if p ∈ S ∩ T then odds A p * odds A p else odds A p
  have sub := union_subset hs ht
  have h := crt_tensor (S ∪ T) A N X (fun p hp => pr p (sub hp)) r s
  have eval (n : ℕ) : term A S n * term A T n =
      ∏ p ∈ S ∪ T, if ∃ a ∈ A, p ∣ n+a then r p else s p := by
    unfold term
    rw [← prod_union_inter]
    rw [← prod_filter_mul_prod_filter_not (s := S ∪ T) (p := fun p => p ∈ S ∩ T)]
    have eq : (S ∪ T).filter (fun p => p ∈ S ∩ T) = S ∩ T := by ext; simp; tauto
    rw [eq]
    -- split the right hand product at the intersection as well
    conv_rhs => rw [← prod_filter_mul_prod_filter_not (s := S ∪ T) (p := fun p => p ∈ S ∩ T),eq]
    rw [mul_right_comm]
    congr 1
    · rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      simp only [r,s,ite_eq_left hp]; split <;> rfl
    · apply prod_congr rfl
      intro p hp
      simp only [r,s,ite_eq_right (mem_filter.mp hp).2]
  have err : (∏ p ∈ S ∪ T, (|s p| + |r p - s p| * p)) ≤ (D:ℝ)^6 := by
    calc
      _ ≤ ∏ p ∈ S ∪ T, (p:ℝ)^3 := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
        intro p hp
        obtain ⟨_,a,b⟩ := local_bound A (pr p (sub hp)) (lt p (sub hp))
        have m := local_err (by exact_mod_cast (pr p (sub hp)).two_le : (2:ℝ) ≤ p) a b
        unfold r s
        split
        · exact m.2
        · exact m.1
      _ ≤ _ := by
        rw [prod_pow,show 6=2*3 by rfl,pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        have hi : 1 ≤ ∏ p ∈ S ∩ T, p := prod_pos (fun p hp => (pr p (hs (mem_inter.mp hp).1)).pos)
        have hle := Nat.mul_le_mul ds dt
        rw [← prod_union_inter] at hle
        have hle' := (Nat.le_mul_of_pos_right _ hi).trans hle
        rw [sq,← Nat.cast_prod]
        exact_mod_cast hle'
  let g := fun p => s p + (r p - s p) * q A p
  have main : (X:ℝ) * ∏ p ∈ S ∪ T, g p =
      (if S = T then (X:ℝ) * ∏ p ∈ S, odds A p else 0) := by
    split
    · next he =>
      rw [← he,union_idempotent]
      congr 1
      apply prod_congr rfl
      intro p hp
      simp only [g,s,r,← he,inter_self,hp,ite_true]
      exact (local_main (local_bound A (pr p (hs hp)) (lt p (hs hp))).1).2
    · next he =>
      have hex : ∃ p ∈ S ∪ T, p ∉ S ∩ T := by
        by_contra! hn
        exact he (Subset.antisymm (fun _ hp => (mem_inter.mp (hn _ (mem_union_left _ hp))).2)
          (fun _ hp => (mem_inter.mp (hn _ (mem_union_right _ hp))).1))
      obtain ⟨p,hp,hn⟩ := hex
      rw [prod_eq_zero hp, mul_zero]
      simp only [g,s,r,ite_eq_right hn]
      exact (local_main (local_bound A (pr p (sub hp)) (lt p (sub hp))).1).1
  simp_rw [eval]
  rw [← main,add_comm _ ((D:ℝ)^6)]
  apply sub_le_iff_le_add.mp
  exact (le_abs_self _).trans (h.trans err)
#print axioms orthog
end
end Gaps.Overlap
