import Q484.Curve.CurveIrreducible
import Q484.Geometry.Closure
import Q484.Geometry.AffineEval
import Q484.Local.DualTranslate

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem dense_differences {G X Y : Type*} [AddCommGroup G] [TopologicalSpace G]
    [TopologicalSpace X] (tr : ∀ a : G, Continuous (fun x : G => a + x))
    (inv : Continuous (fun x : G => -x)) (i : Y → X) (hi : DenseRange i)
    (f : X → G) (hf : Continuous f)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : X × X =>
      f z.1 - f z.2) : Set G)) :
    Dense (AddSubgroup.closure (Set.range fun z : Y × Y => f (i z.1) - f (i z.2)) : Set G) := by
  let H := AddSubgroup.closure (Set.range fun z : Y × Y => f (i z.1) - f (i z.2))
  let B := pointClosure H tr inv
  have hb : IsClosed (B : Set G) := isClosed_closure
  have ext (g : X → G) (hg : Continuous g) (h : ∀ y, g (i y) ∈ B) (x : X) : g x ∈ B := by
    apply closure_minimal (s := Set.range i) (t := g ⁻¹' (B : Set G)) _ (hb.preimage hg) (hi x)
    rintro _ ⟨y,rfl⟩
    exact h y
  have le : AddSubgroup.closure (Set.range fun z : X × X => f z.1 - f z.2) ≤ B := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change f x - f y ∈ B
    rw [sub_eq_add_neg]
    refine ext (fun a => f x + -f a) ((tr _).comp (inv.comp hf)) ?_ y
    intro b
    rw [add_comm]
    refine ext (fun a => -f (i b) + f a) ((tr _).comp hf) ?_ x
    intro a
    rw [add_comm, ← sub_eq_add_neg]
    exact subset_closure (s := (H : Set G)) (AddSubgroup.subset_closure
      (show f (i a) - f (i b) ∈ Set.range (fun z : Y × Y => f (i z.1) - f (i z.2)) from
        ⟨(a,b),rfl⟩))
  intro z
  exact closure_minimal (show _ ⊆ (B : Set G) from le) hb (gen z)

variable {F : Type} [Field F] [IsAlgClosed F] (X : Over (Spec (.of F)))
  [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] (A : AbelianVariety F)
  (morph : X ⟶ A.variety) (U : X.left.Opens) (hu : IsAffineOpen U)
  (hn : (U : Set X.left).Nonempty)

include hn in
theorem generated_open
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : A.points) - Additive.ofMul (z.2 ≫ morph)) : Set A.points)) :
    let Y := Over.mk (chartBase F Γ(X.left,U))
    let i : Y ⟶ X := Over.homMk hu.fromSpec (sectionAlgebra_fromSpec (A := X) U hu)
    Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ Y) × (fieldSource F ⟶ Y) =>
      (Additive.ofMul (z.1 ≫ i ≫ morph) : A.points) - Additive.ofMul (z.2 ≫ i ≫ morph)) :
      Set A.points) := by
  let Y := Over.mk (chartBase F Γ(X.left,U))
  let i : Y ⟶ X := Over.homMk hu.fromSpec (sectionAlgebra_fromSpec (A := X) U hu)
  have hi : DenseRange (fun y : fieldSource F ⟶ Y => y ≫ i) := by
    have hs : Topology.IsInducing (pointSupport X) := ⟨rfl⟩
    apply dense_iff_inter_open.mpr
    intro W hW hne
    obtain ⟨V,hV,rfl⟩ := hs.isOpen_iff.mp hW
    obtain ⟨a,ha⟩ := hne
    obtain ⟨x,hx,hx'⟩ := (denseRange_pointSupport X).exists_mem_open
      (U.isOpen.inter hV) (dense_iff_inter_open.mp (hV.dense ⟨pointSupport X a,ha⟩) U U.isOpen hn)
    have hr : Set.range x.left ⊆ Set.range hu.fromSpec := by
      rw [hu.range_fromSpec]
      rintro _ ⟨z,rfl⟩
      rw [show z = (⊥ : PrimeSpectrum F) from Subsingleton.elim (α := PrimeSpectrum F) _ _]
      exact hx
    let y : fieldSource F ⟶ Y := Over.homMk (IsOpenImmersion.lift hu.fromSpec x.left hr)
      (by
        change _ ≫ chartBase F Γ(X.left,U) = _
        rw [← show hu.fromSpec ≫ X.hom = chartBase F Γ(X.left,U) from Over.w i,
          ← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w x)
    have hy : y ≫ i = x := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
    exact ⟨x,hx',y,hy⟩
  simpa only [Category.assoc] using dense_differences (G := A.points)
    (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)
    _ hi (fun x => Additive.ofMul (x ≫ morph)) (pointZariski_continuous X A.variety morph) gen

end Q484.Curve
