import Q484.Readout.GridLogPhase
import Q484.Readout.FullGridPerm

namespace Q484.Readout
noncomputable section

variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
  (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
  (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

private theorem finCast_add (x y : Fin N) :
    ((x+y).val : ZMod N) = x.val + (y.val : ZMod N) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

theorem fullGridPerm_add (x y : FullGrid (Fin n) N) :
    fullGridPerm label hi ho Q hf g (x+y) =
      fullGridPerm label hi ho Q hf g x + fullGridPerm label hi ho Q hf g y := by
  simp only [fullGridPerm_apply, gridPerm_apply, Prod.fst_add, Prod.snd_add,
    map_add, Pi.add_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hs (v : Fin n → ZMod N) : (x.1 + y.1).val • v = x.1.val • v + y.1.val • v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, finCast_add, add_mul]
  rw [hs, add_add_add_comm]
  <;> rfl

def shiftRow (y : FullGrid (Fin n) N) (i : Fin d) : ZMod N :=
  Sum.elim (fun _ => (y.1.val : ZMod N))
    (fun p => Option.elim p.1 (y.2.1 p.2) (fun j => y.2.2 j p.2)) (h i)

theorem shiftRow_add (x y : FullGrid (Fin n) N) (i : Fin d) :
    shiftRow h (x+y) i = shiftRow h x i + shiftRow h y i := by
  unfold shiftRow
  rcases h i with _ | ⟨_ | j,k⟩
  · exact finCast_add x.1 y.1
  · rfl
  · rfl

theorem gridCharacterResidue_sum (u : Fin d → ZMod N) (a : ℤ)
    (m : Option (Fin n) → Fin n → ℤ)
    (ha : (a : ZMod N) = u (h.symm (.inl ())))
    (hm : ∀ j i, (m j i : ZMod N) = u (h.symm (.inr (j,i))))
    (y : FullGrid (Fin n) N) :
    gridCharacterResidue a m y = ∑ i, u i * shiftRow h y i := by
  rw [← Equiv.sum_comp h.symm (fun i => u i * shiftRow h y i)]
  simp only [gridCharacterResidue, ha, hm, shiftRow, Equiv.apply_symm_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim, add_assoc]


def shiftResidue (u : Fin d → ZMod N) (y : FullGrid (Fin n) N) : ZMod N :=
  ∑ i, u i * shiftRow h (fullGridPerm label hi ho Q hf g y) i

theorem shiftResidue_eq (u : Fin d → ZMod N) (y : FullGrid (Fin n) N) :
    shiftResidue label hi ho Q hf g h u y =
      gridCharacterResidue ((u (h.symm (.inl ()))).val : ℤ)
        (fun j i => ((u (h.symm (.inr (j,i)))).val : ℤ))
        (fullGridPerm label hi ho Q hf g y) := by
  symm
  exact gridCharacterResidue_sum h u _ _ (by simp) (by intros; simp) _

theorem shiftResidue_add_left (u v : Fin d → ZMod N) (y : FullGrid (Fin n) N) :
    shiftResidue label hi ho Q hf g h (u+v) y =
      shiftResidue label hi ho Q hf g h u y + shiftResidue label hi ho Q hf g h v y := by
  simp only [shiftResidue, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem shiftResidue_add_right (u : Fin d → ZMod N) (x y : FullGrid (Fin n) N) :
    shiftResidue label hi ho Q hf g h u (x+y) =
      shiftResidue label hi ho Q hf g h u x + shiftResidue label hi ho Q hf g h u y := by
  simp only [shiftResidue, fullGridPerm_add, shiftRow_add, mul_add, Finset.sum_add_distrib]

end
end Q484.Readout

