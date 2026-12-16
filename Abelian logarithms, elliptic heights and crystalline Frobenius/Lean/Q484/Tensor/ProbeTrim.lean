import Q484.Spectral.IncidentProduct
import Q484.Spectral.SystemIncidence

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

variable {S : Type} (I : Set S) (D : S → Type) (h : ∀ s, s ∉ I → Unique (D s))

def probeExt (x : ∀ i : ↥I, D i.val) (s : S) : D s :=
  if hs : s ∈ I then x ⟨s, hs⟩ else (h s hs).default

@[simp] theorem probeExt_apply (x : ∀ i : ↥I, D i.val) (i : ↥I) :
    probeExt I D h x i.val = x i := by
  rw [probeExt, dif_pos i.property]

@[simp] theorem probeExt_restrict (x : ∀ s, D s) :
    probeExt I D h (fun i => x i.val) = x := by
  funext s
  unfold probeExt
  split
  · rfl
  · rename_i hs
    exact ((h s hs).uniq (x s)).symm

def probeExtEquiv : (∀ i : ↥I, D i.val) ≃ (∀ s, D s) where
  toFun := probeExt I D h
  invFun x i := x i.val
  left_inv x := funext (probeExt_apply I D h x)
  right_inv := probeExt_restrict I D h

def probeTrimSite (s : S) :
    D s ≃ incidenceBasis (fun i : ↥I => i.val) (fun i => D i.val) s where
  toFun x i := cast (congrArg D i.property.symm) x
  invFun z := if hs : s ∈ I then z ⟨⟨s,hs⟩,rfl⟩ else (h s hs).default
  left_inv x := by
    dsimp
    split
    · rfl
    · rename_i hs
      exact ((h s hs).uniq x).symm
  right_inv z := by
    funext i
    rcases i with ⟨⟨t,ht⟩,e⟩
    change t = s at e
    subst s
    simp [ht]

theorem probe_trim [Fintype S] [Fintype ↥I] [∀ s, Fintype (D s)]
    (P : OrdinarySystem S) (V : (∀ s, D s) → ℂ) :
    P.value D V = P.placed (fun i : ↥I => i.val) (fun i => D i.val)
      (fun x => V (probeExt I D h x)) := by
  unfold OrdinarySystem.placed
  have aux (E : S → Type) (fin : ∀ s, Fintype (E s)) (f : ∀ s, D s ≃ E s)
      (T : (∀ s, E s) → ℂ) (he : ∀ x, V x = T (fun s => f s (x s))) :
      P.value D V = @OrdinarySystem.value S _ P E fin T := by
    letI : ∀ s, Fintype (E s) := fin
    exact (congrArg (P.value D) (funext he)).trans (P.relabel f T)
  refine aux _ _ (probeTrimSite I D h) _ ?_
  intro x
  change V x = V (probeExt I D h (fun i => x i.val))
  rw [probeExt_restrict]

end
end Q484.Tensor
