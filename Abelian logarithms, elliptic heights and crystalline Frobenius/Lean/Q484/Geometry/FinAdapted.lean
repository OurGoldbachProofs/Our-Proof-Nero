import Q484.Geometry.ChooseChart
import Q484.Geometry.PullIndependent

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {ρ : Type} [Fintype ρ]

theorem VectorExtension.fin_adapted_parameters
    [FiniteDimensional K (lieSpace E.total E.origin)]
    (D : A.parameters ρ) (hd : A.goodParameters D)
    (hs : tangentSurjectiveAt E.projection E.origin) :
    ∃ (n : ℕ) (C : E.parameters (Fin n)) (j : ρ ↪ Fin n)
      (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U), E.goodParameters C ∧
      ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i) := by
  classical
  have he : E.origin ≫ E.projection = A.origin :=
    congrArg Additive.toMul (map_zero (E.project (fieldSource K)))
  obtain ⟨s, fs, C, j, h, hc, hj⟩ :=
    E.adapted_parameters D hd.1 he (E.pull_independent D hd he hs)
  let e := Fintype.equivFin s
  let B : E.parameters (Fin (Fintype.card s)) := ⟨C.U, C.he, fun i => C.coord (e.symm i)⟩
  refine ⟨_, B, j.trans e.toEmbedding, h, ⟨fun i => hc.1 (e.symm i), ?_⟩, ?_⟩
  · constructor
    · intro x y hxy
      apply hc.2.1
      funext i
      have hi : Lie.eval E.total E.origin x (C.germ (e.symm (e i))) =
          Lie.eval E.total E.origin y (C.germ (e.symm (e i))) := congrFun hxy (e i)
      rwa [e.symm_apply_apply] at hi
    · intro y
      obtain ⟨x,hx⟩ := hc.2.2 (fun i => y (e i))
      refine ⟨x, ?_⟩
      funext i
      exact (congrFun hx (e.symm i)).trans (congrArg y (e.apply_symm_apply i))
  · intro i
    change C.coord (e.symm (e (j i))) = _
    rw [e.symm_apply_apply]
    exact hj i

end Q484.Geometry
