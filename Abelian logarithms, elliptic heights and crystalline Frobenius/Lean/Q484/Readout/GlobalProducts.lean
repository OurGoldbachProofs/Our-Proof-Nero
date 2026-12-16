import Q484.Readout.GlobalRows
import Q484.Readout.GlobalOrdered

namespace Q484.Readout
open Matrix Q484.Main

variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

theorem globalOrdered_product (k : ℕ) (g : G) (v : Fin k → Letter I → ZMod N) :
    globalOrdered label hinj honto Q hQ k g (fun w => ∏ i, v i (w i)) =
      fun w => ∏ i, globalLetter label hinj honto Q hQ g (v i) (w i) := by
  let A := LinearMap.toMatrix' (globalLetter label hinj honto Q hQ g).toLinearMap
  have hv (i : Fin k) : globalLetter label hinj honto Q hQ g (v i) = A *ᵥ v i := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  funext x
  simp only [hv]
  change (∑ y : Fin k → Letter I, (∏ i, A (x i) (y i)) * ∏ i, v i (y i)) =
    ∏ i, ∑ j, A (x i) j * v i j
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem globalOrdered_rows (k : ℕ) (g : G) (x : Fin k → ℕ)
    (w : Fin k → I → ZMod N) (S : Fin k → I → I → ZMod N) :
    ∃ w' : Fin k → I → ZMod N, ∃ S' : Fin k → I → I → ZMod N,
      (∀ i, g • (x i • Q + label (w i)) = x i • Q + label (w' i)) ∧
      (∀ i j, g • label (S i j) = label (S' i j)) ∧
      globalOrdered label hinj honto Q hQ k g
        (fun a => ∏ i, globalRow (x i) (w i) (S i) (a i)) =
        fun a => ∏ i, globalRow (x i) (w' i) (S' i) (a i) := by
  choose w' S' hw hS he using fun i =>
    globalLetter_rows label hinj honto Q hQ g (x i) (w i) (S i)
  refine ⟨w', S', hw, hS, ?_⟩
  rw [globalOrdered_product label hinj honto Q hQ k g
    (fun i => globalRow (x i) (w i) (S i))]
  simp only [he]

end Q484.Readout

