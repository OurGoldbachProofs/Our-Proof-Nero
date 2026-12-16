import Q484.Geometry.ChartExistence
import Q484.Rank.LieDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
variable {F : Type} [Field F] (A : AbelianVariety F)

theorem affine_good_restrict {ι : Type} [Fintype ι] (C : A.parameters ι)
    (good : A.goodParameters C) :
    ∃ D : A.parameters ι, A.goodParameters D ∧ IsAffineOpen D.U ∧
      D.U ≤ C.U ∧ ∀ i, D.germ i = C.germ i := by
  obtain ⟨U,ha,hu,hs⟩ := exists_isAffineOpen_mem_and_subset C.he
  have hle : U ≤ C.U := hs
  let D : A.parameters ι :=
    ⟨U,hu,fun i => A.variety.left.presheaf.map (homOfLE hle).op (C.coord i)⟩
  have hg (i) : D.germ i = C.germ i :=
    A.variety.left.presheaf.germ_res_apply (homOfLE hle) _ hu (C.coord i)
  refine ⟨D,⟨?_,?_⟩,ha,hle,hg⟩
  · intro i
    exact (sectionValue_restrict A.variety A.origin hle (C.coord i) hu).trans (good.1 i)
  · simpa only [hg] using good.2

theorem affine_good :
    ∃ (g : ℕ) (C : A.parameters (Fin g)), A.goodParameters C ∧ IsAffineOpen C.U := by
  obtain ⟨g,C,hC⟩ := A.exists_goodParameters
  obtain ⟨D,hD,ha,_⟩ := affine_good_restrict A C hC
  exact ⟨g,D,hD,ha⟩

theorem affine_good_of_dim {d : ℕ} (h : finrank F (lieSpace A.variety A.origin) = d) :
    ∃ C : A.parameters (Fin d), A.goodParameters C ∧ IsAffineOpen C.U := by
  obtain ⟨g,C,hC,ha⟩ := affine_good A
  have he : g = d := by simpa using (Q484.Rank.card_eq_lie_finrank A C hC).trans h
  subst g
  exact ⟨C,hC,ha⟩

end Q484.Curve
