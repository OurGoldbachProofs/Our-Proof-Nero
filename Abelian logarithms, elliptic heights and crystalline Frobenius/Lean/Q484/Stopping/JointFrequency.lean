import Q484.Stopping.SelectedJetMatrix

namespace Q484.Stopping

variable {R κ : Type*} [DecidableEq R] [DecidableEq κ] {n N : ℕ} [NeZero N]

def jointFrequency (key : Fin n ↪ R × κ) :
    (Fin n → Fin N) ↪ (R → Multiplicative (κ → ZMod N)) where
  toFun i r := Multiplicative.ofAdd fun k => (selectedFrequency key i).toAdd (r, k)
  inj' := by
    intro i j e
    apply (selectedFrequency key (N := N)).injective
    apply Multiplicative.toAdd.injective
    funext x
    exact congrArg (fun f : Multiplicative (κ → ZMod N) => f.toAdd x.2) (congrFun e x.1)

variable [Fintype R] [Fintype κ]

theorem jointFrequency_char (S : AddSubgroup (κ → ZMod N)) (key : Fin n ↪ R × κ)
    (r : R) (i : Fin n → Fin N) (g : Multiplicative S) :
    (latticePair S (jointFrequency key i r) g : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) *
          (if (key p).1 = r then g.toAdd.val (key p).2 else 0)).val / N) := by
  let T : AddSubgroup (R × κ → ZMod N) := ⊤
  let x : Multiplicative T := Multiplicative.ofAdd
    ⟨fun a => if a.1 = r then g.toAdd.val a.2 else 0, AddSubgroup.mem_top _⟩
  refine Eq.trans ?_ (selectedFrequency_char T key i x)
  rw [latticePair_apply, latticePair_apply]
  change ZMod.stdAddChar (∑ k, (selectedFrequency key i).toAdd (r,k) * g.toAdd.val k) =
    ZMod.stdAddChar (∑ a : R × κ, (selectedFrequency key i).toAdd a *
      (if a.1 = r then g.toAdd.val a.2 else 0))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [mul_ite]

theorem jointFrequency_node (h : κ → ℂ) (key : Fin n ↪ R × κ)
    (r : R) (i : Fin n → Fin N) :
    latticeNode h (jointFrequency key i r) = ∑ p, ((i p).val : ℂ) *
      (if (key p).1 = r then h (key p).2 else 0) := by
  refine Eq.trans ?_ (selectedFrequency_node
    (fun a : R × κ => if a.1 = r then h a.2 else 0) key i)
  rw [latticeNode, latticeNode, integralForm_apply, integralForm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [mul_ite, latticeLift, jointFrequency]
  rfl

end Q484.Stopping

