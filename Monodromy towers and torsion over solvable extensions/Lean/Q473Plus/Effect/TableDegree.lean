import Q473Plus.Effect.UniformDegree

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
variable {R : Type*} [Ring R] {k : ℕ}

abbrev ProductTable (k : ℕ) := Fin k → Fin k → Fin k → ℤ

def tableTrace (c : ProductTable k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (Matrix.of (c i) * Matrix.of (c j)).trace

theorem tableTrace_eq (D : Coordinates (1 : R) k) :
    tableTrace (regularCoefficients D) =
      TraceDual.gram (op ∘ basisElement D) (oppositeTrace D) := by
  ext i j
  change (D.action (basisElement D i) * D.action (basisElement D j)).trace =
    (D.action (basisElement D j * basisElement D i)).trace
  rw [action_product]

def candidateBound (rankCap g : ℕ)
    (catalog : (s : ℕ) → Finset (ProductTable s)) : ℕ :=
  uniformDegree rankCap
    ((Finset.range (rankCap+1)).sup fun s => (catalog s).sup tableBound)
    ((Finset.range (rankCap+1)).sup fun s =>
      (catalog s).sup fun c => (tableTrace c).det.natAbs) g

theorem candidate_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (rankCap : ℕ) (hs : k ≤ rankCap)
    (catalog : (s : ℕ) → Finset (ProductTable s))
    (mem : regularCoefficients D ∈ catalog k)
    (nondeg : (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (x y : R) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (hy : e * y * f = y) (hxy : x * y = a • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ m : ℕ, 0 < m →
      {P : M | e • P = P ∧ m • P = 0}.Finite ∧
      {P : M | e • P = P ∧ m • P = 0}.ncard ≤ m ^ (2 * n))
    (divisible : ∀ m : ℕ, 0 < m → Function.Surjective (fun P : M => m • P)) :
    ∃ z : R, f * z * e = z ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ z • P = Q) ∧
      {P : M | e • P = P ∧ z • P = 0}.Finite ∧
      {P : M | e • P = P ∧ z • P = 0}.ncard ≤ candidateBound rankCap g catalog := by
  let d := (tableTrace (regularCoefficients D)).det.natAbs
  letI : NeZero d := ⟨Int.natAbs_ne_zero.mpr nondeg⟩
  unfold candidateBound
  refine uniform_degree he hf D d (by rw [← tableTrace_eq]) hs ?_ ?_
    estimate x y a ha hx hyx hy hxy hn torsion divisible
  · apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    exact Finset.le_sup (f := tableBound) mem
  · apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    exact Finset.le_sup (f := fun c => (tableTrace c).det.natAbs) mem

end Q473Plus.Effect.RankTables

