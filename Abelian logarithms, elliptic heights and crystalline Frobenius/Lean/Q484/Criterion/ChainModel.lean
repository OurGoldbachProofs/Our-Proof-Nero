import Q484.Criterion.ModelData
import Q484.Spectral.Sites

namespace Q484.Criterion

open Q484.Spectral

variable {J J' : Type} {z base overhead : ℝ}

noncomputable def ModelData.relabel (e : J ≃ J') (Z : J → ℝ)
    (M : ModelData J' (Z ∘ e.symm) z base overhead) :
    ModelData J Z z base overhead := by
  letI := M.finiteL
  refine {
    L := M.L
    A := M.A
    nonemptyA := M.nonemptyA
    finiteL := M.finiteL
    p := fun l j => M.p l (e j)
    e := M.e
    hp := fun l j => M.hp l (e j)
    P := fun a T => M.P a (T ∘ e.symm)
    D := M.D
    hD := M.hD
    main := ?_
    power := ?_
    c := M.c
    decomp := ?_
    sumBound := ?_
    value := M.value }
  · intro a l x hx
    simpa [Function.comp_def] using M.main a l x hx
  · intro a l n hn v c hv h
    simp only [Function.comp_def, Equiv.apply_symm_apply] at hv ⊢
    apply M.power a l n hn v c hv
    intro x
    simpa using h (fun i => e.symm (x i))
  · funext j
    simpa [Finset.sum_apply] using congrFun M.decomp (e j)
  · intro a T hT
    have eq : (∑ l, M.c l • T l) ∘ e.symm = ∑ l, M.c l • (T l ∘ e.symm) := by
      funext j
      simp [Finset.sum_apply]
    rw [eq]
    exact M.sumBound a (fun l => T l ∘ e.symm) hT

noncomputable def chainModel {s d t : ℕ} (Z : ChainEntries s d t → ℝ)
    (M : ModelData ((i : ChainSites s) → siteBasis s d t i)
      (Z ∘ (groupLegs s d t).symm) z base overhead) :
    ModelData (ChainEntries s d t) Z z base overhead :=
  ModelData.relabel (groupLegs s d t) Z M

end Q484.Criterion
