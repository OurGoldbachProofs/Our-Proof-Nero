import Mathlib

namespace Q484.Signed

/-- This applies in particular to the subgroup of local fixed points.
A repetition modulo H replaces any factorization of the quotient order. -/
theorem cyclotomic_away_div {M : Type*} [AddCommGroup M] (p : ℕ)
    (H : AddSubgroup M) [Finite (M ⧸ H)]
    (hp : Function.Surjective (fun x : H => p • x)) (x : M) (n : ℕ) :
    ∃ y : M, ∃ k : ℕ, p^k • (p^n • y - x) = 0 := by
  have divide (m : ℕ) (u : H) : ∃ v : H, p^m • v = u := by
    induction m generalizing u with
    | zero => exact ⟨u, by simp⟩
    | succ m ih =>
      obtain ⟨w,hw⟩ := hp u
      obtain ⟨v,hv⟩ := ih w
      exact ⟨v, by rw [pow_succ',mul_smul,hv]; exact hw⟩
  let seq := fun i : ℕ => QuotientAddGroup.mk' H (p^(n*i) • x)
  obtain ⟨i,j,hij,he⟩ : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases hij.lt_or_gt with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have hm : p^(n*i) • x - p^(n*j) • x ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' H (_ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨v,hv⟩ := divide (n*i+n) ⟨_,hm⟩
  have hv' : p^(n*i+n) • v.val = p^(n*i) • x - p^(n*j) • x :=
    congrArg Subtype.val hv
  have hle : n*i+n ≤ n*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left n hij
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨v.val + p^d • x,n*i,?_⟩
  rw [smul_sub,← mul_smul,← pow_add,smul_add,hv',← mul_smul,← pow_add,← hd,
    sub_add_cancel,sub_self]

end Q484.Signed
