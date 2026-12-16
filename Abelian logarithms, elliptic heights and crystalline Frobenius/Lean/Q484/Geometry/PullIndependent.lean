import Q484.Geometry.CompleteParameters
import Q484.Geometry.PullChart
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry Module
namespace Q484.Geometry

variable {K : Type} [Field K] {ρ : Type} [Fintype ρ]

theorem independent_of_surjective_coordinates {V : Type} [AddCommGroup V] [Module K V]
    (f : ρ → Dual K V) (h : Function.Surjective (fun v : V => fun i => f i v)) :
    LinearIndependent K f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨v, hv⟩ := h (fun j => if j = i then 1 else 0)
  have he (j : ρ) : f j v = if j = i then 1 else 0 := congrFun hv j
  have hh := LinearMap.congr_fun hc v
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, he] using hh

/-- Surjectivity on tangent vectors, expressed directly on all germs. -/
def tangentSurjectiveAt {X Y : Over (Spec (.of K))} (f : X ⟶ Y) (x : fieldSource K ⟶ X) :
    Prop :=
  ∀ v : lieSpace Y (x ≫ f), ∃ w : lieSpace X x,
    ∀ a : Lie.localRing Y (x ≫ f), Lie.eval X x w (f.left.stalkMap (pointSupport X x) a) =
      Lie.eval Y (x ≫ f) v a

theorem pull_differentials_independent {X Y : Over (Spec (.of K))}
    (f : X ⟶ Y) (x : fieldSource K ⟶ X) {y : fieldSource K ⟶ Y}
    (he : x ≫ f = y) (C : RegularChart Y y ρ)
    (hc : Function.Surjective (fun v : lieSpace Y y => fun i => Lie.eval Y y v (C.germ i)))
    (hs : tangentSurjectiveAt f x) :
    LinearIndependent K (germDifferential X x ∘ (C.pull f he).germ) := by
  subst y
  apply independent_of_surjective_coordinates
  intro t
  obtain ⟨v, hv⟩ := hc t
  obtain ⟨w, hw⟩ := hs v
  refine ⟨w, ?_⟩
  funext i
  have h := hw (C.germ i)
  have heq : f.left.stalkMap (pointSupport X x) (C.germ i) =
      (C.pull f rfl).germ i :=
    f.left.germ_stalkMap_apply C.U (pointSupport X x) C.he (C.coord i)
  rw [heq] at h
  exact h.trans (congrFun hv i)

theorem VectorExtension.pull_independent {A : AbelianVariety K} (E : VectorExtension A)
    (D : A.parameters ρ) (hd : A.goodParameters D)
    (he : E.origin ≫ E.projection = A.origin)
    (hs : tangentSurjectiveAt E.projection E.origin) :
    LinearIndependent K
      (germDifferential E.total E.origin ∘ (D.pull E.projection he).germ) :=
  pull_differentials_independent E.projection E.origin he D hd.2.2 hs

end Q484.Geometry
