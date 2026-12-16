import Q484.Readout.GaloisRows

namespace Q484.Readout
open Matrix Q484.Main

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

theorem galOrdered_product (k : ℕ) (g : G) (v : Fin k → Letter I → ZMod ℓ) :
    galOrdered hd label hinj honto Q hQ k g (fun w => ∏ i, v i (w i)) =
      fun w => ∏ i, galLetter hd label hinj honto Q hQ g (v i) (w i) := by
  let A := LinearMap.toMatrix' (galLetter hd label hinj honto Q hQ g).toLinearMap
  have hv (i : Fin k) : galLetter hd label hinj honto Q hQ g (v i) = A *ᵥ v i := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  funext x
  simp only [hv]
  change (∑ y : Fin k → Letter I, (∏ i, A (x i) (y i)) * ∏ i, v i (y i)) =
    ∏ i, ∑ j, A (x i) j * v i j
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem galOrdered_rows (k : ℕ) (g : G) (x : Fin k → ℕ)
    (w : Fin k → I → ZMod N) (S : Fin k → I → I → ZMod N) :
    ∃ w' : Fin k → I → ZMod N, ∃ S' : Fin k → I → I → ZMod N,
      (∀ i, g • (x i • Q + label (w i)) = x i • Q + label (w' i)) ∧
      (∀ i j, g • label (S i j) = label (S' i j)) ∧
      galOrdered hd label hinj honto Q hQ k g
        (fun a => ∏ i, residueRow hd (x i) (w i) (S i) (a i)) =
        fun a => ∏ i, residueRow hd (x i) (w' i) (S' i) (a i) := by
  choose w' S' hw hS he using fun i =>
    galLetter_rows hd label hinj honto Q hQ g (x i) (w i) (S i)
  refine ⟨w', S', hw, hS, ?_⟩
  rw [galOrdered_product hd label hinj honto Q hQ k g
    (fun i => residueRow hd (x i) (w i) (S i))]
  simp only [he]

end Q484.Readout
