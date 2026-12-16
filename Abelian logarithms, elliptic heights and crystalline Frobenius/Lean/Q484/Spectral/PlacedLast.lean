import Q484.Spectral.LastFactorCost
import Q484.Spectral.SystemIncidence
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical
variable {s : ℕ} {C H : Type}

def lastLegPlace (hs : 0 < s) (b : Bool) : Bool → ExtendedSites s
  | false => lastPlace hs (.inl b)
  | true => lastPlace hs (.inr ())

def lastLegType (C H : Type) : Bool → Type
  | false => C
  | true => H

abbrev lastLegBasis (hs : 0 < s) (C H : Type) (b : Bool) :=
  incidenceBasis (lastLegPlace hs b) (fun _ => lastLegType C H b)

def lastLegSplit (hs : 0 < s) (C H : Type) (i : ExtendedSites s) :
    incidenceBasis (lastPlace hs) (lastDim C H (C × H)) i ≃
      (∀ b, lastLegBasis hs C H b i) where
  toFun x
    | false, ⟨false,h⟩ => x ⟨.inl false,h⟩
    | false, ⟨true,h⟩ => (x ⟨.inr (),h⟩).1
    | true, ⟨false,h⟩ => x ⟨.inl true,h⟩
    | true, ⟨true,h⟩ => (x ⟨.inr (),h⟩).2
  invFun y
    | ⟨.inl false,h⟩ => y false ⟨false,h⟩
    | ⟨.inl true,h⟩ => y true ⟨false,h⟩
    | ⟨.inr (),h⟩ => (y false ⟨true,h⟩, y true ⟨true,h⟩)
  left_inv x := by
    funext j
    rcases j with ⟨((_ | _) | ⟨⟩),h⟩ <;> rfl
  right_inv y := by
    funext b j
    rcases j with ⟨(_ | _),h⟩ <;> cases b <;> rfl

def lastLegTensor (hs : 0 < s) (A : Matrix C C ℂ) (B : Matrix H H ℂ) :
    ∀ b, (∀ i, lastLegBasis hs C H b i) → ℂ
  | false => incidenceTensor (lastLegPlace hs false) (fun _ => C) (fun y => A (y false) (y true))
  | true => incidenceTensor (lastLegPlace hs true) (fun _ => H) (fun y => B (y false) (y true))

private theorem valueInstances {S : Type} [Fintype S] (G : OrdinarySystem S)
    {D : S → Type} {F F' : ∀ i, Fintype (D i)} {T : (∀ i, D i) → ℂ} :
    @OrdinarySystem.value S _ G D F T = @OrdinarySystem.value S _ G D F' T := by
  rw [Subsingleton.elim F F']

variable [Fintype C] [Fintype H]

instance lastLegTypeFinite : ∀ b, Fintype (lastLegType C H b)
  | false => inferInstanceAs (Fintype C)
  | true => inferInstanceAs (Fintype H)

theorem placedLastProduct (G : OrdinarySystem (ExtendedSites s)) (hs : 0 < s)
    (A : Matrix C C ℂ) (B : Matrix H H ℂ) :
    G.placed (lastPlace hs) (lastDim C H (C × H)) (lastProduct A B) =
      G.placed (lastLegPlace hs false) (fun _ => C) (fun y => A (y false) (y true)) *
      G.placed (lastLegPlace hs true) (fun _ => H) (fun y => B (y false) (y true)) := by
  have he := G.relabel (D := incidenceBasis (lastPlace hs) (lastDim C H (C × H)))
    (E := fun i => ∀ b, lastLegBasis hs C H b i) (lastLegSplit hs C H)
    (siteProduct (d := lastLegBasis hs C H) (lastLegTensor hs A B))
  rw [G.mult Bool (lastLegBasis hs C H) (lastLegTensor hs A B), Fintype.prod_bool, mul_comm] at he
  refine Eq.trans ?_ (he.trans ?_)
  swap
  · unfold OrdinarySystem.placed
    exact congrArg₂ (· * ·) (valueInstances G) (valueInstances G)
  unfold OrdinarySystem.placed
  have hv : incidenceTensor (lastPlace hs) (lastDim C H (C × H)) (lastProduct A B) =
      fun x => siteProduct (d := lastLegBasis hs C H) (lastLegTensor hs A B)
        (fun i => lastLegSplit hs C H i (x i)) := by
    funext x
    rw [siteProduct, Fintype.prod_bool, mul_comm]
    rfl
  rw [hv]
  exact valueInstances G

end
end Q484.Spectral
