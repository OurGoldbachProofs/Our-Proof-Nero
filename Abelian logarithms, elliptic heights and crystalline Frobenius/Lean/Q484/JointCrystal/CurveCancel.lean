import Q484.JointCrystal.ModTensorMul
import Q484.JointCrystal.Modular
import Q484.Height.MarkReduction

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Matrix
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
  {p k : ℕ} [Fact p.Prime]

theorem pureLift_of_columns (i j : J → I) (e : ZMod p)
    (E : Set (FrameWord I J k → ℤ))
    (mark : ∀ u c, ∀ x ∈ equationSpace (ZMod p) E,
      modTensor p (markFieldMatrix i j e 1 u c) x ∈ equationSpace (ZMod p) E)
    (b : Fin 5 → ℤ) (M : Matrix (Col I J) (Col I J) (ZMod p))
    (stable : ∀ x ∈ equationSpace (ZMod p) E, modTensor p M x ∈ equationSpace (ZMod p) E)
    (h₀ : M .scalar .scalar = 1)
    (hcol : ∀ r s, pureColumn s → s ≠ .scalar →
      M r s = shearColMatrix (fun t => (b t : ZMod p)) r s)
    (hrow : ∀ r, pureColumn r →
      M r .scalar = shearColMatrix (fun t => (b t : ZMod p)) r .scalar) :
    pureLift E p b := by
  let u := fun a : I => (M (.log a 0) .scalar, M (.log a 1) .scalar)
  let c := fun a : J => M (.center a) .scalar +
    e * (M (.log (i a) 0) .scalar * (u (j a)).2 -
      M (.log (i a) 1) .scalar * (u (j a)).1)
  refine ⟨markFieldMatrix i j e 1 u c * M,?_,?_⟩
  · intro x hx
    rw [modTensor_mul]
    exact mark u c _ (stable x hx)
  intro r s hs
  change (markFieldMatrix i j e 1 u c *ᵥ (fun t => M t s)) r = _
  rw [markFieldMatrix_mulVec]
  by_cases he : s = .scalar
  · subst s
    cases r with
    | log a t =>
      fin_cases t <;> simp [markFieldAct,u,h₀,shearColMatrix,pureColMatrix]
    | center a => simp [markFieldAct,c,h₀,shearColMatrix,pureColMatrix]
    | _ => exact hrow _ trivial
  have hz : M .scalar s = 0 := by
    rw [hcol _ _ hs he]
    cases s <;> simp_all [pureColumn,shearColMatrix,pureColMatrix]
  have hl (a : I) (t : Fin 2) : M (.log a t) s = 0 := by
    rw [hcol _ _ hs he]
    cases s <;> simp_all [pureColumn,shearColMatrix,pureColMatrix]
  rw [← hcol r s hs he]
  cases r <;> simp [markFieldAct,hz,hl]

end Q484.JointCrystal
