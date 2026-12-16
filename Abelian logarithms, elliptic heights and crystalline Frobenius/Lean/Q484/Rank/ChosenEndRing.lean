import Q484.Rank.ChosenEnd
import Q484.Rank.OverDense
import Q484.Rank.BaseReduced

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K E : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Field E] [Algebra ℚ E]



private theorem chosenEnd_realization (s : endRing A K) (f : A.variety ⟶ A.variety)
    (hf : ∀ x : A.pointsOver K, s.val x = Additive.ofMul (x.toMul ≫ f))
    (y : A.pointsOver E) : chosenEnd A K E s y = Additive.ofMul (y.toMul ≫ f) := by
  let u := Classical.choose s.property
  have hu : ∀ x : A.pointsOver K, s.val x = Additive.ofMul (x.toMul ≫ u) :=
    (Classical.choose_spec s.property).2
  have he : u = f := by
    letI := reduced_smooth_scheme A.variety.hom
    apply Over.OverMorphism.ext
    have hdom : IsDominant (equalizer.ι u.left f.left) := by
      refine ⟨(over_dense K A.variety).mono ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : x ≫ u = x ≫ f := congrArg Additive.toMul
        ((hu (Additive.ofMul x)).symm.trans (hf (Additive.ofMul x)))
      have h : x.left ≫ u.left = x.left ≫ f.left := congrArg (fun z => z.left) hx
      refine ⟨equalizer.lift x.left h (⊥ : PrimeSpectrum K), ?_⟩
      exact congrArg (fun g : Spec (.of K) ⟶ A.variety.left =>
        g (⊥ : PrimeSpectrum K)) (equalizer.lift_ι x.left h)
    exact ext_of_isDominant_of_isSeparated A.variety.hom
      ((Over.w u).trans (Over.w f).symm)
      (equalizer.ι u.left f.left) (equalizer.condition _ _)
  exact congrArg (fun g => Additive.ofMul (y.toMul ≫ g)) he

theorem chosenEnd_zero (x : A.pointsOver E) : chosenEnd A K E 0 x = 0 := by
  rw [chosenEnd_realization A K E 0 1 (fun y => congrArg Additive.ofMul
    (MonObj.comp_one (M := A.variety) y.toMul).symm) x]
  exact congrArg Additive.ofMul (MonObj.comp_one x.toMul)

theorem chosenEnd_one (x : A.pointsOver E) : chosenEnd A K E 1 x = x := by
  rw [chosenEnd_realization A K E 1 (𝟙 _) (fun y => congrArg Additive.ofMul
    (Category.comp_id y.toMul).symm) x]
  exact congrArg Additive.ofMul (Category.comp_id x.toMul)

theorem chosenEnd_add (s t : endRing A K) (x : A.pointsOver E) :
    chosenEnd A K E (s + t) x = chosenEnd A K E s x + chosenEnd A K E t x := by
  obtain ⟨f, _, hf⟩ := s.property
  obtain ⟨g, _, hg⟩ := t.property
  have h : ∀ y : A.pointsOver K, (s + t).val y = Additive.ofMul (y.toMul ≫ (f * g)) := by
    intro y
    change s.val y + t.val y = _
    rw [hf, hg, MonObj.comp_mul]
    rfl
  rw [chosenEnd_realization A K E _ _ h, chosenEnd_realization A K E _ _ hf,
    chosenEnd_realization A K E _ _ hg, MonObj.comp_mul]
  rfl

theorem chosenEnd_mul (s t : endRing A K) (x : A.pointsOver E) :
    chosenEnd A K E (s * t) x = chosenEnd A K E s (chosenEnd A K E t x) := by
  obtain ⟨f, _, hf⟩ := s.property
  obtain ⟨g, _, hg⟩ := t.property
  have h : ∀ y : A.pointsOver K, (s * t).val y = Additive.ofMul (y.toMul ≫ g ≫ f) := by
    intro y
    change s.val (t.val y) = _
    rw [hf, hg]
    exact congrArg Additive.ofMul (Category.assoc y.toMul g f)
  rw [chosenEnd_realization A K E _ _ h, chosenEnd_realization A K E _ _ hg,
    chosenEnd_realization A K E _ _ hf]
  exact congrArg Additive.ofMul (Category.assoc x.toMul g f).symm

noncomputable def chosenEndRing : endRing A K →+* AddMonoid.End (A.pointsOver E) where
  toFun := chosenEnd A K E
  map_zero' := AddMonoidHom.ext (chosenEnd_zero A K E)
  map_one' := AddMonoidHom.ext (chosenEnd_one A K E)
  map_add' s t := AddMonoidHom.ext (chosenEnd_add A K E s t)
  map_mul' s t := AddMonoidHom.ext (chosenEnd_mul A K E s t)

end Q484.Rank


