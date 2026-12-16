import Q484.Signed.CMBlockFill
import Q484.Signed.CMLogRatio

namespace Q484.Signed
open Q484.Height

theorem cm_ratio_fill {I K : Type} [Field K] {ι A : I → Type}
    [LinearOrder (Σ i, ι i)] [∀ i, AddCommGroup (A i)]
    (v : ∀ i, ι i → A i) (d S : ∀ i, A i → K)
    (g : Kˣ →* Multiplicative K) (q t : (Σ i, ι i) → K)
    (b : K) (mixed : PairIndex (Σ i, ι i) → K) :
    ∃ z : PairIndex (Σ i, ι i) → K,
      (∀ i a c,
        let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
        bernardiUpperLog g (d i (v i a + v i c) * S i (v i a) * S i (v i c) /
          (d i (v i a) * d i (v i c) * S i (v i a + v i c))) =
          z e - t e.val.1 * q e.val.2 - b * q e.val.1 * q e.val.2) ∧
      ∀ e, e.val.1.1 ≠ e.val.2.1 → z e = mixed e := by
  let f := fun i a c =>
    let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
    bernardiUpperLog g (d i (v i a + v i c) * S i (v i a) * S i (v i c) /
      (d i (v i a) * d i (v i c) * S i (v i a + v i c))) +
      t e.val.1 * q e.val.2 + b * q e.val.1 * q e.val.2
  have hf : ∀ i a c, f i a c = f i c a := by
    intro i a c
    dsimp only [f]
    rw [Sym2.eq_swap, add_comm (v i a) (v i c),
      mul_right_comm (d i (v i c + v i a)) (S i (v i a)) (S i (v i c)),
      mul_comm (d i (v i a)) (d i (v i c))]
  obtain ⟨z,hz,hm⟩ := cm_block_fill ι f hf mixed
  refine ⟨z,?_,hm⟩
  intro i a c
  dsimp only
  rw [hz]
  dsimp only [f]
  ring

end Q484.Signed
