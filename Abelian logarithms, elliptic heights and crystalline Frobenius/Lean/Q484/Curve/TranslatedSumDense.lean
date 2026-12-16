import Q484.Curve.SumDominant
import Q484.Curve.SumDominantScheme
import Q484.Rank.LieDimension

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
variable {F : Type} [Field F] [IsAlgClosed F] (A : AbelianVariety F) {g : ℕ}

set_option maxHeartbeats 1400000 in
theorem translatedSumDense {T : Type*} (f : T → A.points) (x : T)
    (hg : Dense (AddSubgroup.closure (Set.range fun z : T × T => f z.1 - f z.2) : Set A.points))
    (hi : IsIrreducible (Set.range f))
    (C : A.parameters (Fin g)) (good : A.goodParameters C) :
    Dense (Set.range (fun v : Fin g → T => ∑ i, f (v i))) := by
  let h := fun t => -f x + f t
  have h0 : 0 ∈ Set.range h := ⟨x,neg_add_cancel _⟩
  have gen : Dense (AddSubgroup.closure (Set.range h) : Set A.points) := by
    apply hg.mono
    change AddSubgroup.closure (Set.range fun z : T × T => f z.1 - f z.2) ≤ AddSubgroup.closure (Set.range h)
    rw [AddSubgroup.closure_le]
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have eq : f u - f v = h u - h v := by unfold h; abel
    change f u - f v ∈ AddSubgroup.closure (Set.range h)
    rw [eq]
    exact (AddSubgroup.closure (Set.range h)).sub_mem
      (AddSubgroup.subset_closure (Set.mem_range_self u))
      (AddSubgroup.subset_closure (Set.mem_range_self v))
  have hirr : IsIrreducible (Set.range h) := by
    have he : Set.range h = (fun y => -f x + y) '' Set.range f :=
      Set.range_comp (fun y => -f x + y) f
    rw [he]
    exact hi.image _ (pointTranslation_continuous A.variety _).continuousOn
  have dim : Module.finrank F (lieSpace A.variety (0 : A.points).toMul) ≤ g := by
    exact le_of_eq (by simpa using (card_eq_lie_finrank A C good).symm)
  have hd := sumDominant_dense A h h0 gen hirr g dim
  intro y
  have hm : g • f x + (-(g • f x) + y) ∈
      closure ((fun z => g • f x + z) '' Set.range (fun v : Fin g → T => ∑ i, h (v i))) :=
    image_closure_subset_closure_image (pointTranslation_continuous A.variety (g • f x))
      ⟨_,hd (-(g • f x) + y),rfl⟩
  rw [add_neg_cancel_left] at hm
  apply closure_mono _ hm
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  refine ⟨v,?_⟩
  simp [h,Finset.sum_add_distrib]

end Q484.Curve
