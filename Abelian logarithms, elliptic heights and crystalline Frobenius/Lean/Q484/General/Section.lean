import Q484.Stopping.SelectedSection
import Q484.General.DenseSelection

namespace Q484.General
open Q484.Main Q484.Scales Q484.Stopping Filter Module

theorem section_basis {κ : Type} [Fintype κ] [DecidableEq κ] {b d : ℕ}
    (hb : 0 < b) (hd : d = Fintype.card κ)
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ) :
    ∀ᶠ r in atTop, ∀ j : ℕ, ∀ F : Set (κ → ℤ),
      (∀ f ∈ F, ∀ y, (f y).natAbs ≤ 2^prevBits b r j) →
      let V := equationSpace ℚ F ⊓ LinearMap.ker φ
      ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (rationalLattice V),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r j) ∧
        V = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ)) := by
  obtain ⟨g,T,hg,he⟩ := section_equations φ
  filter_upwards [eventually_ge_atTop (d.factorial*d+d+T*d+1)] with r hr
  intro j F hF V
  obtain ⟨u,m,hum,B,hB,hspan⟩ := sectionBasis F g _ T hF hg
  have hi : rationalLattice V = integralSolutions (insert g F) := (he F).2.symm
  rw [hi]
  refine ⟨m,B,?_,(he F).1.symm.trans hspan⟩
  intro i y
  apply (hB i y).trans
  exact_mod_cast section_height_bound (j := j) hb hr (hum.trans hd.symm)

end Q484.General

