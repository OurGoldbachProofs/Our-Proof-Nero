import Q484.MovingCompare.LatticeRegisters

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Q484.Compression
open scoped Classical

variable {d k N : ℕ} [NeZero N]
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))

noncomputable def labelRelabel : S ≃ relabelGroup g S where
  toFun x := ⟨tensorRelabel k g x.val, x.val, x.property,rfl⟩
  invFun y := ⟨(tensorRelabel k g).symm y.val, by
    obtain ⟨x,hx,he⟩ := y.property
    change tensorRelabel k g x = y.val at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext ((tensorRelabel k g).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((tensorRelabel k g).apply_symm_apply y.val)

theorem relabel_registers {w m : ℕ} (hm : S.index = m)
    {W : Submodule ℚ ((Fin k → Fin d) → ℚ)} (v : Module.Basis (Fin w) ℤ (lattice W)) :
    let S' := relabelGroup g S
    let f := latticeMap N v
    let T := (S' ⊓ f.range).comap S'.subtype
    let idx := (S' ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index
    m * Nat.card (S'.comap f) = idx * N ^ Fintype.card (Fin w) ∧
    Nat.card (S' ⧸ T) * (idx * N ^ w) = N ^ (d^k) ∧
    ∃ r : ((Fin k → Fin d) → ZMod N) →+ (Fin w → ZMod N), Function.LeftInverse r f ∧
    ∃ e : S ≃ (S' ⧸ T) × (S'.comap f), ∀ x : S,
      r (tensorRelabel k g x.val) = r (cosetRep T (e x).1).val + (e x).2.val := by
  intro S' f T idx
  obtain ⟨hcard,hfreq,r,hi,e,he⟩ :=
    lattice_registers S' ((relabelGroup_index g S).trans hm) v
  refine ⟨hcard,?_,r,hi,(labelRelabel g S).trans e, fun x => he (labelRelabel g S x)⟩
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hfreq
  exact hfreq

end Q484.MovingCompare
