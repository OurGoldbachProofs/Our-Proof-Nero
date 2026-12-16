import Q484.Local.ChartRestriction

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local
attribute [local instance] chartAlgebra

/-- Shrink the domain of a fixed family of parameters without changing
the indexing type or the germs. No finite-type assumption is needed. -/
theorem affineParameters {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) :
    ∃ (V : RegularChart A e ρ) (hle : V.U ≤ C.U), IsAffineOpen V.U ∧
      (∀ i, V.germ i = C.germ i) ∧
      ∀ (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ V.U),
        V.evalK x hx = C.evalK x (hle hx) := by
  obtain ⟨U, ha, hu, hs⟩ := exists_isAffineOpen_mem_and_subset C.he
  have hle : U ≤ C.U := hs
  let V : RegularChart A e ρ :=
    ⟨U, hu, fun i => A.left.presheaf.map (homOfLE hle).op (C.coord i)⟩
  refine ⟨V, hle, ha, ?_, ?_⟩
  · intro i
    exact A.left.presheaf.germ_res_apply (homOfLE hle) _ hu (C.coord i)
  · intro x hx
    funext i
    have hp : V.U ≤ (𝟙 A.left) ⁻¹ᵁ C.U := by simpa using hle
    have h := DFunLike.congr_fun (chartEvaluation_restrict V C (𝟙 A) hp x hx) (C.coord i)
    change chartEvaluation V x hx (Scheme.Hom.appLE (𝟙 A.left) C.U V.U hp (C.coord i)) =
      chartEvaluation C (x ≫ 𝟙 A) (hp hx) (C.coord i) at h
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp,
      Category.comp_id] at h
    exact h

end Q484.Local
