import Q484.Geometry.BasePoints
import Q484.Geometry.Abelian

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

theorem powerAxis {K L : Type} [Field K] [Field L] [Algebra K L]
    (A : AbelianVariety K) (P : Over (Spec (.of K))) {I : Type}
    (π : I → (P ⟶ A.variety))
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P π))
    (x y : Over.mk (fieldSpecMap K L) ⟶ P) (i : I)
    (he : ∀ j, j ≠ i → x ≫ π j = y ≫ π j) :
    ∃ u : (ambientBase A.variety L).left ⟶ (ambientBase P L).left,
      (ambientBasePoint (x ≫ π i)).left ≫ u = (ambientBasePoint x).left ∧
      (ambientBasePoint (y ≫ π i)).left ≫ u = (ambientBasePoint y).left := by
  classical
  let T := Over.mk (pullback.snd A.variety.hom (fieldSpecMap K L) ≫ fieldSpecMap K L)
  let a : T ⟶ A.variety := Over.homMk (pullback.fst _ _) pullback.condition
  let b : T ⟶ Over.mk (fieldSpecMap K L) := Over.homMk (pullback.snd _ _) rfl
  let d : I → (T ⟶ A.variety) := fun j => if j = i then a else b ≫ x ≫ π j
  let f : T ⟶ P := Fan.IsLimit.lift h d
  let u : (ambientBase A.variety L).left ⟶ (ambientBase P L).left :=
    pullback.lift f.left (pullback.snd A.variety.hom (fieldSpecMap K L)) (Over.w f)
  have hu (z : Over.mk (fieldSpecMap K L) ⟶ P)
      (hz : ∀ j, j ≠ i → x ≫ π j = z ≫ π j) :
      (ambientBasePoint (z ≫ π i)).left ≫ u = (ambientBasePoint z).left := by
    let t : Over.mk (fieldSpecMap K L) ⟶ T :=
      Over.homMk (ambientBasePoint (z ≫ π i)).left (by
        change (ambientBasePoint (z ≫ π i)).left ≫
          pullback.snd _ _ ≫ fieldSpecMap K L = fieldSpecMap K L
        rw [← Category.assoc, ambientBasePoint_snd, Category.id_comp])
    have ht : t ≫ f = z := by
      apply Fan.IsLimit.hom_ext h
      intro j
      change (t ≫ f) ≫ π j = z ≫ π j
      rw [Category.assoc, show f ≫ π j = d j from Fan.IsLimit.fac h d j]
      by_cases hj : j = i
      · subst j
        rw [show d i = a from if_pos rfl]
        exact Over.OverMorphism.ext (ambientBasePoint_fst (z ≫ π i))
      · have hb : t ≫ b = 𝟙 _ := Over.OverMorphism.ext (ambientBasePoint_snd (z ≫ π i))
        rw [show d j = b ≫ x ≫ π j from if_neg hj, ← Category.assoc, hb, Category.id_comp]
        exact hz j hj
    apply pullback.hom_ext
    · rw [Category.assoc, show u ≫ pullback.fst _ _ = f.left from pullback.lift_fst _ _ _,
        ambientBasePoint_fst]
      exact congrArg (fun w : Over.mk (fieldSpecMap K L) ⟶ P => w.left) ht
    · rw [Category.assoc, show u ≫ pullback.snd _ _ =
        pullback.snd A.variety.hom (fieldSpecMap K L) from pullback.lift_snd _ _ _,
        ambientBasePoint_snd, ambientBasePoint_snd]
  exact ⟨u, hu x (fun _ _ => rfl), hu y he⟩

end Q484.Rank

