import Q484.General.MarkAutomorphism
import Q484.Readout.FullGridPerm

namespace Q484.FourierCut
open Q484.Readout Q484.General
noncomputable section
variable {I E G : Type} {N : ℕ} [NeZero N] [AddCommGroup E] [Group G]
    [DistribMulAction G E] (label : (I → ZMod N) →+ E)

def nodeLabel : (I → ZMod N) →+ E × ℤ :=
  label.prod 0

theorem nodeLabel_inj (hi : Function.Injective label) :
    Function.Injective (nodeLabel label) :=
  fun _ _ h => hi (congrArg Prod.fst h)

theorem nodeLabel_onto (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t) :
    ∀ t : E × ℤ, N • t = 0 → ∃ v, nodeLabel label v = t := by
  rintro ⟨t,j⟩ ht
  obtain ⟨v,hv⟩ := ho t (congrArg Prod.fst ht)
  have hj : N • j = 0 := congrArg Prod.snd ht
  rw [nsmul_eq_mul] at hj
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  exact ⟨v, Prod.ext hv ((mul_eq_zero.mp hj).resolve_left hn).symm⟩

abbrev NodeGroup (E : Type) [AddCommGroup E] (N : ℕ) :=
  ↥(MulAction.stabilizer ((E × ℤ) ≃ₗ[ℤ] (E × ℤ)) (N • ((0,1) : E × ℤ)))

theorem nodeFixed (E : Type) [AddCommGroup E] (N : ℕ) (g : NodeGroup E N) :
    g • (N • ((0,1) : E × ℤ)) = N • ((0,1) : E × ℤ) := g.property

def nodeAut (g : G) (u : E) : AddAut (E × ℤ) where
  toFun p := (g • (p.1 + p.2 • u), p.2)
  invFun p := (g⁻¹ • p.1 - p.2 • u, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    refine Prod.ext ?_ rfl
    change g • (p.1 + q.1 + (p.2 + q.2) • u) = g • (p.1 + p.2 • u) + g • (q.1 + q.2 • u)
    rw [add_smul, ← smul_add]
    congr 1
    abel

def nodeAction (g : G) (b : I → ZMod N) : NodeGroup E N :=
  ⟨(nodeAut g (label b)).toIntLinearEquiv, by
    have hz : N • b = 0 := by funext i; simp [Pi.smul_apply, nsmul_eq_mul]
    have hb : N • label b = 0 := by rw [← map_nsmul, hz, map_zero]
    change nodeAut g (label b) (N • ((0,1) : E × ℤ)) = _
    simp [nodeAut, hb]⟩

variable [Fintype I] [DecidableEq I] (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)

set_option maxHeartbeats 1200000 in
theorem node_perm (g : G) (b : I → ZMod N) (x : FullGrid I N) :
    fullGridPerm (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
      (0,1) (nodeFixed E N) (nodeAction label g b) x =
      fullGridPerm label hi ho 0 (fun _ : G => by simp) g (markAddEquiv b x) := by
  have ht (v : I → ZMod N) :
      torsionAction (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
        (nodeAction label g b) v = torsionAction label hi ho g v := by
    apply hi
    have he := congrArg Prod.fst (label_torsionAction (nodeLabel label)
      (nodeLabel_inj label hi) (nodeLabel_onto label ho) (nodeAction label g b) v)
    change label _ = g • (label v + (0 : ℤ) • label b) at he
    simpa only [zero_smul, add_zero, label_torsionAction] using he
  have hs : shiftLabel (nodeLabel label) (nodeLabel_onto label ho)
      (0,1) (nodeFixed E N) (nodeAction label g b) = torsionAction label hi ho g b := by
    apply hi
    have he := congrArg Prod.fst (label_shiftLabel (nodeLabel label) (nodeLabel_onto label ho)
      (0,1) (nodeFixed E N) (nodeAction label g b))
    change label _ = g • ((0:E) + (1:ℤ) • label b) - 0 at he
    simpa only [one_smul, zero_add, sub_zero, label_torsionAction] using he
  have hz : shiftLabel label ho 0 (fun _ : G => by simp) g = 0 := by
    apply hi
    rw [label_shiftLabel, smul_zero, sub_zero, map_zero]
  simp only [fullGridPerm_apply, gridPerm_apply, markAddEquiv_apply, ht, hs, hz,
    map_add, map_nsmul, smul_zero, add_zero]

theorem node_perm_inv (g : G) (b : I → ZMod N) (x : Multiplicative (FullGrid I N)) :
    fullGridPerm (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
      (0,1) (nodeFixed E N) (nodeAction label g b) ((markMulEquiv b).symm x).toAdd =
      fullGridPerm label hi ho 0 (fun _ : G => by simp) g x.toAdd := by
  rw [node_perm]
  exact congrArg (fullGridPerm label hi ho 0 (fun _ : G => by simp) g)
    ((markAddEquiv b).apply_symm_apply x.toAdd)

end
end Q484.FourierCut
