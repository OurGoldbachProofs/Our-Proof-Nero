import Q484.Readout.GlobalOrdered

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Upper Q484.Stopping

theorem reduce_ordered_any {N ℓ : ℕ} {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    [NeZero N] [Fact ℓ.Prime] {E : Type} [AddCommGroup E] [DistribMulAction G E]
    (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
    (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)
    (k : ℕ) (dec : DecidableEq (Fin k → Letter I)) :
    @reduceRepresentation _ _ dec _ _ _ _ hd (globalOrdered label hinj honto Q hQ k) =
      galOrdered hd label hinj honto Q hQ k := by
  rw [Subsingleton.elim dec (fun a b => Fintype.decidablePiFintype a b)]
  exact globalOrdered_reduce hd label hinj honto Q hQ k

end Q484.Mixed

