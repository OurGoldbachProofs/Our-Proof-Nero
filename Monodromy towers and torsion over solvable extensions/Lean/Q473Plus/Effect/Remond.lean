import Mathlib

/-! Rémond, Conjectures uniformes sur les variétés abéliennes, Lemma 2.10
and Proposition 2.13(2), pp. 10–12. Here the index type consists of all
members of one K-isogeny class. Both discriminants refer to the product
of two members, and the two degrees are minimal K-isogeny degrees.
The Betti discriminant is the squared covolume. -/
namespace Q473Plus.Effect.Remond

def regularBound (g bettiBound : ℕ) : ℕ :=
  (2 * g) ^ (16 * g ^ 2) * bettiBound

def uniformDegree (g bettiBound : ℕ) : ℕ :=
  (4 * g) ^ (16 * g ^ 3) * regularBound g bettiBound ^ (2 * g)

theorem uniform_of_betti {Class : Type*} {g bettiBound : ℕ} (hg : 0 < g)
    (rank betti regular degree : Class → Class → ℕ)
    (rank_le : ∀ X Y, rank X Y ≤ 4 * (2 * g) ^ 2)
    (positive : ∀ X Y, 0 < degree X Y)
    (betti_le : ∀ X Y, betti X Y ≤ bettiBound)
    (lemma210 : ∀ X Y, regular X Y ≤ (2 * g) ^ rank X Y * betti X Y)
    (prop213 : ∀ γ : ℕ, (∀ X Y, regular X Y ≤ γ) →
      ∀ X Y, degree X Y * degree Y X ≤ (4 * g) ^ (16 * g ^ 3) * γ ^ (2 * g))
    (X Y : Class) : degree X Y ≤ uniformDegree g bettiBound := by
  have hr (U V : Class) : regular U V ≤ regularBound g bettiBound := by
    have h := rank_le U V
    rw [show 4 * (2 * g) ^ 2 = 16 * g ^ 2 by ring] at h
    exact (lemma210 U V).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega : 0 < 2 * g) h) (betti_le U V))
  exact (Nat.le_mul_of_pos_right _ (positive Y X)).trans (prop213 _ hr X Y)

/-- The uniform bound for dimensions 1 through g need not assume that
the supplied discriminant bounds are monotone. -/
def degreeUpTo (g d : ℕ) (bettiBound : ℕ → ℕ → ℕ) : ℕ :=
  max 1 ((Finset.range (g + 1)).sup fun n => uniformDegree n (bettiBound (2 * n) d))

theorem degreeUpTo_spec {g n d a : ℕ} (bettiBound : ℕ → ℕ → ℕ) (hn : n ≤ g)
    (h : a ≤ uniformDegree n (bettiBound (2 * n) d)) :
    a ≤ degreeUpTo g d bettiBound :=
  h.trans ((Finset.le_sup (f := fun m => uniformDegree m (bettiBound (2 * m) d))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _))

end Q473Plus.Effect.Remond
