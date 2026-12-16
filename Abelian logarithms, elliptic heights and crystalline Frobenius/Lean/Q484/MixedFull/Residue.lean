import Q484.MixedFull.Reindex
import Q484.MixedFull.RhoFin
import Q484.Mixed.ReduceOrdered

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Upper Q484.Stopping

theorem fin_residue {N ℓ d : ℕ} {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    [NeZero N] [Fact ℓ.Prime] {E : Type} [AddCommGroup E] [DistribMulAction G E]
    (e : Fin d ≃ Letter I) (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E)
    (hi : Function.Injective label) (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (k : ℕ) (g : G)
    (v : (Fin k → Fin d) → ZMod N) :
    residueMap (Fin k → Fin d) hd (Q484.Tensor.tensorRelabel k
      (reindexUnit e (globalLetter label hi ho Q hf g)) v) =
      rhoFin e k (galOrdered hd label hi ho Q hf k) g (residueMap (Fin k → Fin d) hd v) := by
  funext w
  rw [rhoFin_apply, ← globalOrdered_reduce hd label hi ho Q hf k]
  let x := fun y : Fin k → Letter I => v (e.symm ∘ y)
  change ZMod.castHom hd (ZMod ℓ) (Q484.Tensor.tensorRelabel k
    (reindexUnit e (globalLetter label hi ho Q hf g)) v w) =
      reduceAut hd (globalOrdered label hi ho Q hf k g) (residueMap _ hd x) (e ∘ w)
  rw [reduceAut_apply, reindexUnit_apply]
  rfl

end Q484.Mixed
