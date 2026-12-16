import Q484.Tensor.ProbeTrim
import Q484.Spectral.SweepCellSelector

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {S K : Type} (I : Set S) (D : S → Type) (h : ∀ s, s ∉ I → Unique (D s))

def probeBlockUnique (K : Type) (s : S) (hs : s ∉ I) : Unique (K → D s) where
  default := fun _ => (h s hs).default
  uniq f := by
    funext k
    exact (h s hs).uniq (f k)

theorem probeExt_block_apply (hK : ∀ s, s ∉ I → Unique (K → D s))
    (x : ∀ i : ↥I, K → D i.val) (k : K) :
    (fun s => probeExt I (fun s => K → D s) hK x s k) =
      probeExt I D h (fun i => x i k) := by
  funext s
  by_cases hs : s ∈ I
  · exact (congrFun (probeExt_apply I (fun s => K → D s) hK x ⟨s, hs⟩) k).trans
      (probeExt_apply I D h (fun i => x i k) ⟨s, hs⟩).symm
  · letI : Unique (D s) := h s hs
    exact Subsingleton.elim _ _

variable [Fintype K]

theorem probeTrimBlockWith (hK : ∀ s, s ∉ I → Unique (K → D s))
    (V : K → Fin 3 → (∀ s, D s) → ℂ) (W : Finset (K → Fin 3))
    (x : ∀ i : ↥I, K → D i.val) :
    (∑ w ∈ W, sweepCellTensor D V w) (probeExt I (fun s => K → D s) hK x) =
      (∑ w ∈ W, sweepCellTensor (fun i : ↥I => D i.val)
        (fun k j z => V k j (probeExt I D h z)) w) x := by
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold sweepCellTensor siteProduct
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrArg (V k (w k)) (probeExt_block_apply I D h hK x k)

theorem probeTrimBlock (V : K → Fin 3 → (∀ s, D s) → ℂ) (W : Finset (K → Fin 3))
    (x : ∀ i : ↥I, K → D i.val) :
    (∑ w ∈ W, sweepCellTensor D V w)
      (probeExt I (fun s => K → D s) (probeBlockUnique I D h K) x) =
      (∑ w ∈ W, sweepCellTensor (fun i : ↥I => D i.val)
        (fun k j z => V k j (probeExt I D h z)) w) x :=
  probeTrimBlockWith I D h (probeBlockUnique I D h K) V W x

theorem probe_trim_block_value [Fintype S] [Fintype ↥I] [∀ s, Fintype (D s)]
    (P : OrdinarySystem S) (V : K → Fin 3 → (∀ s, D s) → ℂ) (W : Finset (K → Fin 3)) :
    P.value (fun s => K → D s) (∑ w ∈ W, sweepCellTensor D V w) =
      P.placed (fun i : ↥I => i.val) (fun i => K → D i.val)
        (∑ w ∈ W, sweepCellTensor (fun i : ↥I => D i.val)
          (fun k j z => V k j (probeExt I D h z)) w) := by
  refine (probe_trim I (fun s => K → D s) (probeBlockUnique I D h K) P
    (∑ w ∈ W, sweepCellTensor D V w)).trans ?_
  exact congrArg (P.placed (fun i : ↥I => i.val) (fun i => K → D i.val))
    (funext (probeTrimBlock I D h V W))

end
end Q484.Tensor

