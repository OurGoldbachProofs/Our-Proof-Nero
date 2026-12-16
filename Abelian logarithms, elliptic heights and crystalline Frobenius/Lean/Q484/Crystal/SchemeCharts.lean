import Q484.Crystal.TwoOpenGlue
import Q484.Crystal.ClosedCover
import Q484.Crystal.ClosedExt
import Q484.Crystal.TwoCharts

namespace Q484.Crystal
open AlgebraicGeometry CategoryTheory

universe u
set_option backward.isDefEq.respectTransparency false in
theorem glue_translated_maps {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [IsReduced X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [IsSeparated q] [LocallyOfFiniteType q]
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Infinite G]
    (D : Set G) (hd : Dᶜ.Finite) (r : G → H) (F : G →+ H) (agree : ∀ x ∈ D, F x = r x)
    (U : X.Opens) (V : G → X.Opens)
    (f : U.toScheme ⟶ Y) (g : ∀ t, (V t).toScheme ⟶ Y)
    (hf : f ≫ q = U.ι ≫ p) (hg : ∀ t, g t ≫ q = (V t).ι ≫ p)
    (closed : ∀ t ∈ D, ∀ z : X, IsClosed {z} → ∃ x : G,
      (x ∈ D → z ∈ U) ∧ (x+t ∈ D → z ∈ V t))
    (point : H → Y)
    (charts : ∀ t ∈ D, ∀ z : (U ⊓ V t).toScheme, IsClosed {z} →
      ∃ x ∈ D, x+t ∈ D ∧
        (X.homOfLE (inf_le_left (a := U) (b := V t)) ≫ f) z = point (r x) ∧
        (X.homOfLE (inf_le_right (a := U) (b := V t)) ≫ g t) z = point (r (x+t) - r t)) :
    ∃ t ∈ D, ∃! h : X ⟶ Y, U.ι ≫ h = f ∧ (V t).ι ≫ h = g t := by
  obtain ⟨t,ht,cover,_,compat⟩ := two_chart_extension D hd r F agree
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace p
  have cov : U ⊔ V t = ⊤ := by
    apply closed_cover
    intro z hz
    obtain ⟨x,hx,hy⟩ := closed t ht z hz
    exact (cover x).imp hx hy
  refine ⟨t,ht,twoOpenGlue U (V t) cov f (g t) ?_⟩
  let l := X.homOfLE (inf_le_left (a := U) (b := V t))
  let m := X.homOfLE (inf_le_right (a := U) (b := V t))
  have base : (l ≫ f) ≫ q = (U ⊓ V t).ι ≫ p := by
    rw [Category.assoc,hf,← Category.assoc]; simp [l]
  have base' : (m ≫ g t) ≫ q = (U ⊓ V t).ι ≫ p := by
    rw [Category.assoc,hg,← Category.assoc]; simp [m]
  have : LocallyOfFiniteType ((l ≫ f) ≫ q) := by rw [base]; infer_instance
  apply closed_point_ext (l ≫ f) (m ≫ g t) q (base.trans base'.symm)
  intro z hz
  obtain ⟨x,hx,hy,h1,h2⟩ := charts t ht z hz
  exact h1.trans ((congrArg point (compat x hx hy)).trans h2.symm)

end Q484.Crystal

