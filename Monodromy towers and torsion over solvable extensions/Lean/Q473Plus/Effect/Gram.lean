import Q473Plus.Effect.Coleman
import Q473Plus.Effect.TraceCorner

namespace Q473Plus.Effect.Coleman

/-- Hadamard's determinant inequality in the integral positive-definite case. -/
def Hadamard (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ G : Matrix ι ι ℤ, G.PosDef → (G.det.natAbs : ℝ) ≤ ∏ i, (G i i : ℝ)

theorem corner_le_of_short_diagonal {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℤ) (B : Matrix k k ℤ)
    (M S T : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (left : ∀ i j, M (.inl i) (.inl j) = A i j)
    (right : ∀ i j, M (.inr i) (.inr j) = B i j)
    (orth : ∀ i j, M (.inr i) (.inl j) = 0)
    (G : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (gram : G = (S * T).transpose * M * T)
    (pos : G.PosDef) (regular : G.det ≠ 0)
    {r : ℝ} (short : ∀ i, (G i i : ℝ) ∈ Set.Icc 0 (r ^ 2))
    (hadamard : Hadamard (n ⊕ k)) :
    (A.det.natAbs : ℝ) ≤ (r ^ 2) ^ Fintype.card (n ⊕ k) := by
  have h : A.det.natAbs ≤ G.det.natAbs := by
    rw [gram] at regular ⊢
    exact corner_disc_le_short_gram A B M S T left right orth regular
  calc
    (A.det.natAbs : ℝ) ≤ (G.det.natAbs : ℝ) := by exact_mod_cast h
    _ ≤ ∏ i, (G i i : ℝ) := hadamard G pos
    _ ≤ ∏ _i : n ⊕ k, r ^ 2 :=
      Finset.prod_le_prod₀ (fun i _ => (short i).1) (fun i _ => (short i).2)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]



open Q473.Polar

theorem geometric_disc_le {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {V Y : Type*} [NormedAddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Finite Y] {L : AddSubgroup V}
    (A : Matrix n n ℤ) (B : Matrix k k ℤ)
    (M S T : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (left : ∀ i j, M (.inl i) (.inl j) = A i j)
    (right : ∀ i j, M (.inr i) (.inr j) = B i j)
    (orth : ∀ i j, M (.inr i) (.inl j) = 0)
    (G : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (gram : G = (S * T).transpose * M * T)
    (pos : G.PosDef) (regular : G.det ≠ 0)
    (hadamard : Hadamard (n ⊕ k))
    {g d : ℕ} (hg : 0 < g) (pointCount : ℕ → ℕ → ℕ)
    (hcard : Nat.card Y ≤ pointCount (8 * g) (d * 3 ^ (16 * g ^ 4)))
    (μ : ℕ → ℝ) (hrank : 0 < Fintype.card (n ⊕ k))
    (hcap : Fintype.card (n ⊕ k) ≤ 4 * (8 * g) ^ 2)
    (first : μ 1 ≤ Real.sqrt (2 * ((8 * g : ℕ) : ℝ)))
    (last : 0 ≤ μ (Fintype.card (n ⊕ k)))
    (short : ∀ i, (G i i : ℝ) ∈ Set.Icc 0 (μ (Fintype.card (n ⊕ k)) ^ 2))
    (minima : ∀ i : ℕ, 1 ≤ i → i < Fintype.card (n ⊕ k) → μ i < μ (i + 1) →
      MinimaRanks L i (μ i) (μ (i + 1)))
    (construct : ∀ i : ℕ, 1 ≤ i → i < Fintype.card (n ⊕ k) →
      (primeCutoff (pointCount (8 * g) (d * 3 ^ (16 * g ^ 4))) : ℝ) ^ 2 *
        max (μ i) (Real.sqrt (2 * ((8 * g : ℕ) : ℝ))) < μ (i + 1) →
      Nonempty (MarkedIntersections Y L i
        (primeCutoff (pointCount (8 * g) (d * 3 ^ (16 * g ^ 4)))) (μ i))) :
    A.det.natAbs ≤ geometricBound pointCount g d :=
  disc_le_of_marked_intersections (m := 8 * g) (by positivity) hcard μ hrank hcap
    first last minima construct
    (corner_le_of_short_diagonal A B M S T left right orth G gram pos regular short hadamard)

end Q473Plus.Effect.Coleman


namespace Q473Plus.Effect.Coleman

theorem extension_degree_le {Γ : Type*} [Finite Γ] {rank g d degree : ℕ}
    (hdegree : degree ≤ d) (hcap : rank ≤ 4 * g ^ 2)
    (reduction : Γ → Fin rank → Fin rank → ZMod 3)
    (hinj : Function.Injective reduction) :
    degree * Nat.card Γ ≤ d * 3 ^ (16 * g ^ 4) := by
  apply Nat.mul_le_mul hdegree
  refine (Nat.card_le_card_of_injective reduction hinj).trans ?_
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ))
  exact (Nat.mul_le_mul hcap hcap).trans_eq (by ring)

end Q473Plus.Effect.Coleman
