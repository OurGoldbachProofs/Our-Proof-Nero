import Q484.Geometry.SmoothChart

open CategoryTheory AlgebraicGeometry Module
namespace Q484.Geometry

/-- At the origin, extend the empty family to regular functions whose
differentials form a basis of the cotangent space. -/
theorem AbelianVariety.exists_goodParameters {K : Type} [Field K]
    (A : AbelianVariety K) :
    ∃ (g : ℕ) (D : A.parameters (Fin g)), A.goodParameters D := by
  classical
  have := lieSpace_finite A.variety A.origin
  let C : A.parameters (Fin 0) := ⟨⊤, trivial, fun i => Fin.elim0 i⟩
  obtain ⟨s, fs, B, b, _, _, _, hz, hd⟩ :=
    completeRegularParameters A.variety A.origin C (fun i => Fin.elim0 i)
      (by exact linearIndependent_empty_type)
  let e := Fintype.equivFin s
  let D : A.parameters (Fin (Fintype.card s)) :=
    ⟨B.U, B.he, fun i => B.coord (e.symm i)⟩
  refine ⟨_, D, fun i => hz (e.symm i), ?_⟩
  have hfun : (fun v : lieSpace A.variety A.origin => fun i =>
      Lie.eval A.variety A.origin v (D.germ i)) = (fun v i => (b.reindex e) i v) := by
    funext v i
    rw [Basis.reindex_apply]
    exact congrArg (fun f : Dual K (lieSpace A.variety A.origin) => f v) (hd (e.symm i))
  rw [hfun]
  exact dual_coordinates_bijective (b.reindex e)

end Q484.Geometry
