import Q484.Spectral.MainWireCost
import Q484.Spectral.SystemIncidence
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {S C H : Type}

def mainLegBasis (C H : Type) : Bool → Bool × Bool → Type
  | false => mainSource C Unit
  | true => mainSource Unit H

def mainLegTensor (T : FourTensor (mainSource C Unit)) (V : FourTensor (mainSource Unit H)) :
    ∀ b, FourTensor (mainLegBasis C H b)
  | false => T
  | true => V

def mainLegSplit (p : Bool × Bool → S) (C H : Type) (s : S) :
    incidenceBasis p (mainSource C H) s ≃
      (∀ b, incidenceBasis p (mainLegBasis C H b) s) where
  toFun x
    | false, i => (mainSplit C H i.val (x i)).1
    | true, i => (mainSplit C H i.val (x i)).2
  invFun y i := (mainSplit C H i.val).symm (y false i, y true i)
  left_inv x := by
    funext i
    exact (mainSplit C H i.val).symm_apply_apply (x i)
  right_inv y := by
    funext b i
    have h := (mainSplit C H i.val).apply_symm_apply (y false i, y true i)
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

variable [Fintype S] [Fintype C] [Fintype H]

instance mainLegBasisFinite : ∀ b i, Fintype (mainLegBasis C H b i)
  | false, i => inferInstanceAs (Fintype (mainSource C Unit i))
  | true, i => inferInstanceAs (Fintype (mainSource Unit H i))

private theorem mainValueInst (G : OrdinarySystem S) (d : S → Type)
    (f g : ∀ i, Fintype (d i)) (T : (∀ i, d i) → ℂ) :
    @OrdinarySystem.value S _ G d f T = @OrdinarySystem.value S _ G d g T := by
  cases Subsingleton.elim f g
  rfl

theorem mainValueCongr (G : OrdinarySystem S) (d : S → Type)
    (f g : ∀ i, Fintype (d i)) (T V : (∀ i, d i) → ℂ) (h : T = V) :
    @OrdinarySystem.value S _ G d f T = @OrdinarySystem.value S _ G d g V := by
  subst V
  exact mainValueInst G d f g T

theorem placedMainProduct (G : OrdinarySystem S) (p : Bool × Bool → S)
    (T : FourTensor (mainSource C Unit)) (V : FourTensor (mainSource Unit H)) :
    G.placed p (mainSource C H) (mainEdgeProduct T V) =
      G.placed p (mainSource C Unit) T * G.placed p (mainSource Unit H) V := by
  let D := fun b => incidenceBasis p (mainLegBasis C H b)
  let W := fun b => incidenceTensor p (mainLegBasis C H b) (mainLegTensor T V b)
  have he := G.relabel (D := incidenceBasis p (mainSource C H))
    (E := fun i => ∀ b, D b i) (mainLegSplit p C H) (siteProduct (d := D) W)
  rw [G.mult Bool D W, Fintype.prod_bool, mul_comm] at he
  refine Eq.trans ?_ (he.trans ?_)
  swap
  ·
    unfold OrdinarySystem.placed
    exact congrArg₂ (· * ·) (mainValueInst G (D false) _ _ (W false))
      (mainValueInst G (D true) _ _ (W true))
  unfold OrdinarySystem.placed
  refine mainValueCongr G (incidenceBasis p (mainSource C H)) _ _ _ _ ?_
  funext x
  rw [siteProduct, Fintype.prod_bool, mul_comm]
  rfl

end
end Q484.Spectral
