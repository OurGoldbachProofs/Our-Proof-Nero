import Mathlib

namespace Q484.Curve

open Module

/- §12, lines 4649–4653. In the chart formula for Grassmannian dimension
the quotient has unchanged complementary dimension. -/
theorem hits_quotient_codim {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Submodule K V)
    (r : ℕ) (hs : finrank K S ≤ r) (hr : r ≤ finrank K V) :
    (r - finrank K S) * (finrank K (V ⧸ S) - (r - finrank K S)) +
      finrank K S * (finrank K V - r) = r * (finrank K V - r) := by
  have hd := S.finrank_quotient_add_finrank
  have he : finrank K (V ⧸ S) - (r - finrank K S) = finrank K V - r := by
    omega
  rw [he, ← Nat.add_mul, Nat.sub_add_cancel hs]

variable {ι : Type*} [Fintype ι]

/- Lines 4653–4657. The two dimension inequalities are the geometric
interfaces for a dominant projection and a family over an open curve. -/
theorem hits_incidence_bound (r a s : ι → ℕ) (dimInc : ℕ)
    (hsub : ∀ i, s i ≤ r i)
    (hdom : (∑ i, r i * (a i - r i)) ≤ dimInc)
    (hfib : dimInc ≤ (∑ i, (r i - s i) * (a i - r i)) + 1) :
    (∑ i, s i * (a i - r i)) ≤ 1 := by
  have he : (∑ i, (r i - s i) * (a i - r i)) +
      (∑ i, s i * (a i - r i)) = ∑ i, r i * (a i - r i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Nat.add_mul, Nat.sub_add_cancel (hsub i)]
  omega

/- Lines 4660–4668. At a hit of order ≥3 the zeroth and first jets
must both lie in the plane. A deficient block of width one has zero
plane and cannot contain even the nonzero zeroth jet. -/
theorem hits_jet_obstruction (r a jet : ι → ℕ) (dimInc : ℕ)
    (hsub : ∀ i, jet i ≤ r i)
    (hdom : (∑ i, r i * (a i - r i)) ≤ dimInc)
    (hfib : dimInc ≤ (∑ i, (r i - jet i) * (a i - r i)) + 1)
    (i : ι) (hi : r i < a i) (hne : 0 < jet i)
    (hderiv : 2 ≤ a i → 2 ≤ jet i) : False := by
  have hpos := hsub i
  have hj := hderiv (by omega)
  have hu := hits_incidence_bound r a jet dimInc hsub hdom hfib
  have hl : jet i * (a i - r i) ≤ ∑ j, jet j * (a j - r j) :=
    Finset.single_le_sum (f := fun j => jet j * (a j - r j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hm := Nat.mul_le_mul hj (show 1 ≤ a i - r i by omega)
  omega

/- Lines 4670–4674. For equal multiplicities divisible by n, write
the common multiplicity as b*n. The gap is [centre:Q]*n*(b*n-m*n).
Cancelling n works because even a positive gap in a single block is
at least n. -/
theorem hits_simple_threshold (n b m g rank : ℕ) (s : ι → ℕ)
    (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n))
    (hgap : rank + 2 ≤ g) (hs : ∀ i, 1 ≤ s i) :
    2 ≤ ∑ i, s i * (b * n - m * n) := by
  have he : 2 ≤ Fintype.card ι * (b * n - m * n) := by
    by_contra! h
    have ht : 2 ≤ Fintype.card ι * n * (b * n - m * n) := by
      rw [Nat.mul_sub]
      omega
    have hn : n ≤ 1 := by
      by_cases hz : Fintype.card ι * (b - m) = 0
      · rw [mul_right_comm (Fintype.card ι) n, ← Nat.sub_mul,
          ← mul_assoc (Fintype.card ι) (b - m), hz, zero_mul, zero_mul] at ht
        omega
      · rw [← Nat.sub_mul, ← mul_assoc] at h
        have hu := Nat.mul_le_mul_right n (show 1 ≤ Fintype.card ι * (b - m) by omega)
        omega
    rw [mul_right_comm] at ht
    have hu := Nat.mul_le_mul (show Fintype.card ι * (b * n - m * n) ≤ 1 by omega) hn
    omega
  calc
    2 ≤ Fintype.card ι * (b * n - m * n) := he
    _ = ∑ _i : ι, (b * n - m * n) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa using Nat.mul_le_mul_right (b * n - m * n) (hs i)

end Q484.Curve
