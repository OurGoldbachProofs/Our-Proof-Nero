import Q484.Stopping.TargetLattice
import Q484.Upper.LatticeRegisters

namespace Q484.Stopping

variable {κ κ' : Type} {N : ℕ} (e : κ' ≃ κ)
    (S : AddSubgroup (κ → ZMod N)) (g : (κ → ZMod N) ≃+ (κ → ZMod N))

def targetLabels : S ≃ S.map (targetEquiv N e).toAddMonoidHom where
  toFun x := ⟨targetEquiv N e x.val, x.val, x.property, rfl⟩
  invFun y := ⟨(targetEquiv N e).symm y.val, by
    obtain ⟨a,ha,he⟩ := y.property
    change targetEquiv N e a = y.val at he
    rw [← he, AddEquiv.symm_apply_apply]
    exact ha⟩
  left_inv x := Subtype.ext ((targetEquiv N e).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((targetEquiv N e).apply_symm_apply y.val)

noncomputable def targetOrbitLabels :
    Multiplicative S ≃ (S.map g.toAddMonoidHom).map (targetEquiv N e).toAddMonoidHom :=
  (Upper.latticeLabel S g).trans (targetLabels e _)

theorem targetOrbitLabels_apply (x : Multiplicative S) (i : κ') :
    (targetOrbitLabels e S g x).val i = g x.toAdd.val (e i) := rfl

end Q484.Stopping
