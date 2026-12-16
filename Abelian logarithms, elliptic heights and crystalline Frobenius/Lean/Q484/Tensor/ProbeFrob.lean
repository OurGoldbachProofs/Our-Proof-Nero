import Q484.Spectral.LatticeCellStage

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {I J A B X Y : Type*}
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

private theorem probeSum (e : I ≃ A × X) (u : A → ℝ) (v : X → ℝ) :
    (∑ i, u (e i).1 * v (e i).2) = (∑ a, u a) * ∑ x, v x := by
  refine (Equiv.sum_comp e (fun p => u p.1 * v p.2)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ x : X, u a * v x) = u a * ∑ x, v x
  rw [Finset.mul_sum]

theorem probeFrob (e : I ≃ A × X) (f : J ≃ B × Y)
    (M : Matrix I J ℂ) (V : Matrix A B ℂ) (T : Matrix X Y ℂ)
    (h : ∀ i j, M i j = V (e i).1 (f j).1 * T (e i).2 (f j).2) :
    frobeniusSq M = frobeniusSq V * frobeniusSq T := by
  unfold frobeniusSq
  refine Eq.trans ?_ (probeSum f (fun b => ∑ a, ‖V a b‖ ^ 2)
    (fun y => ∑ x, ‖T x y‖ ^ 2))
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h, norm_mul, mul_pow]
  exact probeSum e (fun a => ‖V a (f j).1‖ ^ 2) (fun x => ‖T x (f j).2‖ ^ 2)

theorem probeFrobRatio (e : I ≃ A × X) (f : J ≃ B × Y)
    (M N : Matrix I J ℂ) (V W : Matrix A B ℂ) (T : Matrix X Y ℂ)
    (hM : ∀ i j, M i j = V (e i).1 (f j).1 * T (e i).2 (f j).2)
    (hN : ∀ i j, N i j = W (e i).1 (f j).1 * T (e i).2 (f j).2)
    (hT : 0 < frobeniusSq T) :
    Real.sqrt (frobeniusSq M) / Real.sqrt (frobeniusSq N) =
      Real.sqrt (frobeniusSq V) / Real.sqrt (frobeniusSq W) := by
  have hv : 0 ≤ frobeniusSq V := by unfold frobeniusSq; positivity
  have hw : 0 ≤ frobeniusSq W := by unfold frobeniusSq; positivity
  rw [probeFrob e f M V T hM, probeFrob e f N W T hN, Real.sqrt_mul hv, Real.sqrt_mul hw]
  exact mul_div_mul_right _ _ (Real.sqrt_pos.2 hT).ne'

attribute [local instance] FixedPorts.positive

theorem probeFrobPos {r R : ℕ} {K : Type} [Fintype K] {P : K → FixedPorts r R}
    {g : Fin r → ℝ} (d : PortChoice P g) : 0 < frobeniusSq (latticeCellMatrix d) := by
  rw [(latticeCellMatrix_signed d).energy]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (∀ a, ZMod (P a).m))

end
end Q484.Tensor

