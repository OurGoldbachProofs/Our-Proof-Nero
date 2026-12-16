import Q484.Smooth.JetReindex
import Q484.Smooth.JetAddition

namespace Q484.Smooth

theorem jetRecur {I T X : Type*} [Fintype I] [DecidableEq T] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T) (χ : T → X → ℂ)
    (z : T → X → Fin d → ℂ) (ψ : T → ℂ) (w : T → Fin d → ℂ) (i : I) (x : X) :
    (Arch.shiftedJet S e p (fun t β => ψ t * ∏ j, w t j ^ β j / ((β j).factorial : ℂ)) *
      Matrix.of (fun k y => χ (e k).1 y * ∏ j,
        z (e k).1 y j ^ ((e k).2.val j) / (((e k).2.val j).factorial : ℂ))) i x =
      let t := p.symm (e i).1
      χ t x * ψ t * ∏ j, (w t j + z t x j) ^ ((e i).2.val j) /
        (((e i).2.val j).factorial : ℂ) := by
  let t := p.symm (e i).1
  dsimp only
  rw [jetReindex S hS e p _ (fun u b y => χ u y *
    ∏ j, z u y j ^ b j / ((b j).factorial : ℂ)) i x]
  rw [← jetAddition (w (p.symm (e i).1)) (z (p.symm (e i).1) x) (e i).2.val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.sub_apply]
  ac_rfl

end Q484.Smooth
