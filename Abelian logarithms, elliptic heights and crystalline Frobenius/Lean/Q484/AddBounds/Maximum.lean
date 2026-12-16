import Q484.AddBounds.Standard
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.AddBounds

theorem translation_maximum {I K : Type} [Field K] [Fintype I] [Nonempty I]
    {A : AbelianVariety K} (L : Type) [NontriviallyNormedField L] [Algebra K L]
    [IsUltrametricDist L] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (o : I → L)
    (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ f) o) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Y : A.pointsOver L) (x y z : I → L),
      Normalized (P.toMul.left ≫ f) x → Normalized (Y.toMul.left ≫ f) y →
      Normalized ((P+Y).toMul.left ≫ f) z → ∀ i j,
      ‖x i * z j - x j * z i‖ ≤ C * Finset.univ.sup' Finset.univ_nonempty
        (fun k => ‖y k - o k‖) := by
  obtain ⟨C,hC,h⟩ := translation_cross L f hf o ho
  refine ⟨C,hC,?_⟩
  intro P Y x y z hx hy hz i j
  let d := Finset.univ.sup' Finset.univ_nonempty (fun k => ‖y k - o k‖)
  have hd (k : I) : ‖y k - o k‖ ≤ d :=
    Finset.le_sup' (fun k => ‖y k - o k‖) (Finset.mem_univ k)
  have h₀ : 0 ≤ d := (norm_nonneg _).trans (hd (Classical.arbitrary I))
  have hp : 0 < C := zero_lt_one.trans_le hC
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀' hp).mpr hbad)
  exact ((lt_div_iff₀' hp).mp hr').not_ge
    (h P Y x y z hx hy hz r (h₀.trans_lt hr) (fun k => (hd k).trans hr.le) i j)

end Q484.AddBounds
