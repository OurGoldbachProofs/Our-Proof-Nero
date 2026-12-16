import Q484.Spectral.FinitePlanar
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
noncomputable section

structure FlatCost (Δ : Set (ℝ × ℝ) → ℝ) where
  cost : ProbeGlobalCost
  normal : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → ℝ × ℝ),
    Function.Injective x → ∃ (Q : OrdinarySystem S) (t : ℝ), ProbeNormal cost x Q t
  binary : ∀ (S : Type) [Fintype S] [Nonempty S] (x : S → ℝ × ℝ),
    Function.Injective x → cost S x (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = Δ (Set.range x)
  singleton : ∀ (S : Type) [Fintype S] [Subsingleton S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 → cost S x D V = 0

namespace FlatCost
variable {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ) (hx : Function.Injective x)

include hx in
theorem globalDiagonal [Nonempty S] (D : Type) [Fintype D] [Nonempty D] :
    F.cost S x (fun i => i ∈ (Set.univ : Set S) → D) (fullDiagonal Set.univ D) =
      Δ (Set.range x) * (log (Fintype.card D) / log 2) := by
  rcases subsingleton_or_nontrivial S with h | h
  · letI := h
    rw [F.singleton S x _ _ (fullDiagonal_ne_zero _ _), ← F.binary S x hx,
      F.singleton S x _ _ (fullDiagonal_ne_zero _ _), zero_mul]
  · letI := h
    obtain ⟨Q,t,n⟩ := F.normal S x hx
    rw [n.value _ _ (fullDiagonal_ne_zero _ _), probe_univ_diagonal_value,
      n.selector (F.binary S x hx)]

variable {δ : Set (ℝ × ℝ) → ℝ} (A : FlatCost (finiteHullExtension δ))

include hx in
theorem existsNormal (ap : 0 < finiteHullExtension δ (Set.range x)) :
    ∃ Q : OrdinarySystem S, ProbeNormal A.cost x Q (finiteHullExtension δ (Set.range x)) := by
  letI := positivePlacement_nonempty δ x ap
  rcases subsingleton_or_nontrivial S with h | h
  · letI := h
    rw [← A.binary S x hx, A.singleton S x _ _ (fullDiagonal_ne_zero _ _)] at ap
    exact (lt_irrefl _ ap).elim
  · letI := h
    obtain ⟨Q,t,n⟩ := A.normal S x hx
    exact ⟨Q, (n.selector (A.binary S x hx)) ▸ n⟩

end FlatCost
end
end Q484.Spectral
