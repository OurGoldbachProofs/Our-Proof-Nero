import Q484.Geometry.AdaptedParameters

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {ρ : Type} [Fintype ρ]

theorem dual_coordinates_bijective {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : Basis ρ K (Dual K V)) :
    Function.Bijective (fun v : V => fun i => b i v) := by
  let T : V →ₗ[K] (ρ → K) := {
    toFun v i := b i v
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro k x; funext i; simp }
  have hinj : Function.Injective T := by
    intro x y h
    apply (Module.bijective_dual_eval K V).1
    ext f
    change f x = f y
    rw [← b.sum_repr f]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun a => b.repr f i • a) (congrFun h i))
  refine ⟨hinj, ?_⟩
  intro w
  obtain ⟨v,hv⟩ := (Module.bijective_dual_eval K V).2 (b.constr K w)
  refine ⟨v, ?_⟩
  funext i
  change (Module.Dual.eval K V v) (b i) = w i
  rw [hv, b.constr_basis]

theorem VectorExtension.adapted_parameters
    [FiniteDimensional K (lieSpace E.total E.origin)]
    (D : A.parameters ρ) (hz : ∀ i, D.evalK A.origin D.he i = 0)
    (he : E.origin ≫ E.projection = A.origin)
    (hg : LinearIndependent K
      (germDifferential E.total E.origin ∘ (D.pull E.projection he).germ)) :
    ∃ (s : Set (Dual K (lieSpace E.total E.origin))) (_ : Fintype s)
      (C : E.parameters s) (j : ρ ↪ s) (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U),
      E.goodParameters C ∧
      ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i) := by
  let B := D.pull E.projection he
  have hb : ∀ i, B.evalK E.origin B.he i = 0 := by
    intro i
    have hh (x : fieldSource K ⟶ A.variety) (hx : x = A.origin)
        (hm : pointSupport A.variety x ∈ D.U) : D.evalK x hm i = 0 := by
      subst x
      exact hz i
    exact (D.pull_evalK E.projection he E.origin B.he i).trans (hh _ he _)
  obtain ⟨s, fs, C, b, j, h, hc, hzero, hdiff⟩ :=
    completeRegularParameters E.total E.origin B hb hg
  refine ⟨s, fs, C, j, h, ⟨hzero, ?_⟩, hc⟩
  have hfun : (fun v : lieSpace E.total E.origin => fun i =>
      Lie.eval E.total E.origin v (C.germ i)) = (fun v i => b i v) := by
    funext v i
    exact congrArg (fun f : Dual K (lieSpace E.total E.origin) => f v) (hdiff i)
  rw [hfun]
  exact dual_coordinates_bijective b

end
end Q484.Geometry

