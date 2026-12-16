import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
open scoped Classical

variable {S I : Type} [Fintype S] [Fintype I] {D E : I → Type}

def incidenceIndex (p : I → S) : (Σ s, {i // p i = s}) ≃ I where
  toFun x := x.2.val
  invFun i := ⟨p i, i, rfl⟩
  left_inv := by rintro ⟨s, i, rfl⟩; rfl
  right_inv _ := rfl

noncomputable def incidenceLinear (p : I → S) (A : ∀ i, Matrix (D i) (E i) ℂ)
    (s : S) : Matrix (incidenceBasis p D s) (incidenceBasis p E s) ℂ :=
  fun x y => ∏ i : {i // p i = s}, A i.val (x i) (y i)

variable [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

theorem incidenceLinear_contract (p : I → S) (A : ∀ i, Matrix (D i) (E i) ℂ)
    (T : (∀ i, E i) → ℂ) :
    contractSites (incidenceLinear p A) (incidenceTensor p E T) =
      incidenceTensor p D (contractSites A T) := by
  funext x
  let z := (incidenceEquiv p D).symm x
  have h : x = incidenceEquiv p D z := ((incidenceEquiv p D).apply_symm_apply x).symm
  rw [h]
  unfold incidenceTensor contractSites
  rw [Equiv.symm_apply_apply, ← Equiv.sum_comp (incidenceEquiv p E)]
  refine Finset.sum_congr rfl fun y _ => ?_
  let f := fun i : I => A i (z i) (y i)
  have hprod : (∏ s : S, ∏ i : {i // p i = s}, f i.val) = ∏ i : I, f i := by
    exact (Fintype.prod_sigma (fun a : Σ s, {i // p i = s} => f a.2.val)).symm.trans
      (Equiv.prod_comp (incidenceIndex p) f)
  exact congrArg (fun c : ℂ => c * T y) hprod

theorem OrdinarySystem.placedMono (P : OrdinarySystem S) (p : I → S)
    (A : ∀ i, Matrix (D i) (E i) ℂ) (T : (∀ i, E i) → ℂ) :
    P.placed p D (contractSites A T) ≤ P.placed p E T := by
  unfold OrdinarySystem.placed
  rw [← incidenceLinear_contract]
  exact P.mono _ _ _ _

end Q484.Spectral
