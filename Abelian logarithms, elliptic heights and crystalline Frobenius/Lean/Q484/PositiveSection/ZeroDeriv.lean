import Q484.Readout.FlowLift

namespace Q484.PositiveSection
open MvPolynomial Q484.Readout
variable {I F : Type*} [Field F] [Fintype I] {l n : ℕ}

noncomputable def zeroWordD (W : Fin l → I → MvPolynomial I F) (i : Fin l) :
    Derivation F (MvPolynomial I F) (MvPolynomial I F) :=
  Derivation.mk' {
    toFun := fun p => ∑ j, W i j * pderiv j p
    map_add' := by intros; simp only [map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a p
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show pderiv j (a • p) = a • pderiv j p from
        (pderiv j).toLinearMap.map_smul a p, mul_smul_comm]
  } (by
    intro p q
    change (∑ j, W i j * pderiv j (p * q)) =
      p • (∑ j, W i j * pderiv j q) + q • (∑ j, W i j * pderiv j p)
    simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm])

theorem zeroWordD_apply (W : Fin l → I → MvPolynomial I F) (i : Fin l)
    (p : MvPolynomial I F) :
    zeroWordD W i p = ∑ j, W i j * pderiv j p := rfl

theorem zeroWordD_word (W : Fin l → I → MvPolynomial I F) (w : Fin n → Fin l)
    (p : MvPolynomial I F) :
    wordDeriv (fun i => zeroWordD W i) w p =
      wordDeriv (fun i q => ∑ j, W i j * pderiv j q) w p := rfl

end Q484.PositiveSection
