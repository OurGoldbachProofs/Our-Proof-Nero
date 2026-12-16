import Q484.Readout.GlobalOrdered

namespace Q484.Readout
open Q484.Upper
noncomputable section

variable {I G : Type} [Group G] {N k : ℕ}

def frequencyAction (ρ : G →* CoordinateAut I N) (κ : (ZMod N)ˣ) (g : G)
    (f : (I → ZMod N) →ₗ[ZMod N] ZMod N) :=
  (κ : ZMod N) • (f.comp (ρ g).symm.toLinearMap)

theorem frequencyAction_apply (ρ : G →* CoordinateAut I N) (κ : (ZMod N)ˣ) (g : G)
    (f : (I → ZMod N) →ₗ[ZMod N] ZMod N) (x : I → ZMod N) :
    frequencyAction ρ κ g f (ρ g x) = (κ : ZMod N) * f x := by
  change (κ : ZMod N) * f ((ρ g).symm (ρ g x)) = _
  rw [LinearEquiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I]

def frequencyPair (f : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N)
    (v : (Fin k → I) → ZMod N) : ZMod N :=
  ∑ x : Fin k → I, (∏ i, f i (Pi.single (x i) 1)) * v x

private theorem frequencyColumn (ρ : G →* CoordinateAut I N) (κ : (ZMod N)ˣ) (g : G)
    (f : (I → ZMod N) →ₗ[ZMod N] ZMod N) (j : I) :
    (∑ a, frequencyAction ρ κ g f (Pi.single a 1) *
      LinearMap.toMatrix' (ρ g).toLinearMap a j) = (κ : ZMod N) * f (Pi.single j 1) := by
  have h (v : I → ZMod N) : (∑ a, v a • (Pi.single a 1 : I → ZMod N)) = v := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne (Ne.symm ha)]
    · simp
  have e := congrArg (frequencyAction ρ κ g f) (h (ρ g (Pi.single j 1)))
  rw [map_sum, frequencyAction_apply] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem frequencyPair_action (ρ : G →* CoordinateAut I N) (κ : (ZMod N)ˣ) (g : G)
    (f : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N) (v : (Fin k → I) → ZMod N) :
    frequencyPair (fun i => frequencyAction ρ κ g (f i))
      ((κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) I k (ρ g) v)) =
      (κ : ZMod N) * frequencyPair f v := by
  let t := κ ^ (1 - (k : ℤ))
  have ht : (t : ZMod N) * (κ : ZMod N) ^ k = (κ : ZMod N) := by
    have e : t * κ ^ k = κ := by
      unfold t
      rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
    exact_mod_cast e
  have h (y : Fin k → I) :
      (∑ x : Fin k → I, (∏ i, frequencyAction ρ κ g (f i) (Pi.single (x i) 1)) *
        ∏ i, LinearMap.toMatrix' (ρ g).toLinearMap (x i) (y i)) =
        (κ : ZMod N) ^ k * ∏ i, f i (Pi.single (y i) 1) := by
    calc
      _ = ∏ i, ∑ a, frequencyAction ρ κ g (f i) (Pi.single a 1) *
          LinearMap.toMatrix' (ρ g).toLinearMap a (y i) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm
      _ = _ := by
        simp only [frequencyColumn, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
  unfold frequencyPair
  rw [orderedTensor_apply]
  change (∑ x : Fin k → I, (∏ i, frequencyAction ρ κ g (f i) (Pi.single (x i) 1)) *
    ((t : ZMod N) * ∑ y : Fin k → I,
      (∏ i, LinearMap.toMatrix' (ρ g).toLinearMap (x i) (y i)) * v y)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = (t : ZMod N) * (∑ x : Fin k → I,
        (∏ i, frequencyAction ρ κ g (f i) (Pi.single (x i) 1)) *
        ∏ i, LinearMap.toMatrix' (ρ g).toLinearMap (x i) (y i)) * v y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h, ← mul_assoc, ht, mul_assoc]

end
end Q484.Readout
