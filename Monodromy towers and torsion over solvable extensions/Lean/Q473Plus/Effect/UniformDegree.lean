import Q473Plus.Effect.IdealDegree
import Q473Plus.Effect.IdealRanks
import Q473Plus.Effect.MetricBranch

namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

def uniformDegree (rankCap operatorCap discCap g : ℕ) : ℕ :=
  (Finset.range (rankCap+1)).sup fun s =>
    (Finset.range (operatorCap+1)).sup fun m =>
      (Finset.range discCap).sup fun d =>
        ActionLists.degreeBound (blocks s m (d+1) s) g

theorem degree_le_uniform {rankCap operatorCap discCap g m d : ℕ} [NeZero d]
    (hs : k ≤ rankCap) (hm : m ≤ operatorCap) (hd : d ≤ discCap) :
    ActionLists.degreeBound (blocks k m d k) g ≤ uniformDegree rankCap operatorCap discCap g := by
  cases d with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ d =>
    unfold uniformDegree
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    exact Finset.le_sup (f := fun a => ActionLists.degreeBound (blocks k m (a+1) k) g)
      (Finset.mem_range.mpr (show d < discCap from hd))

theorem uniform_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    {rankCap operatorCap discCap : ℕ} (hs : k ≤ rankCap)
    (hm : tableBound (regularCoefficients D) ≤ operatorCap) (hdcap : Δ ≤ discCap)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    (hy₀ : e * y₀ * f = y₀) (hxy₀ : x₀ * y₀ = a₀ • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → Function.Surjective (fun P : M => a • P)) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ uniformDegree rankCap operatorCap discCap g := by
  obtain ⟨x,hx,surj,fin,bound⟩ := ideal_degree he hf D Δ hd estimate x₀ y₀ a₀ ha₀
    hx₀ hyx₀ hy₀ hxy₀ hn torsion divisible
  exact ⟨x,hx,surj,fin,bound.trans (degree_le_uniform hs hm hdcap)⟩

end Q473Plus.Effect.RankTables
