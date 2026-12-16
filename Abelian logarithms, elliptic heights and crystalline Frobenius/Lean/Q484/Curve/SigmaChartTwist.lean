import Q484.Curve.ModelMapEquivariant
import Q484.Geometry.SectionExtension
import Q484.Geometry.LogAbelian

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    [NontriviallyNormedField K] [CharZero K] [Algebra F K] {n : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom]
    (C : A.parameters (Fin n))

theorem sigmaChartTwist (good : A.goodParameters C) (p : ℕ) (L : A.points →+ (Fin n → K))
    (hn : A.normalizedLog p C L) :
    letI := modelAction A B e
    ∀ σ : F ≃ₐ[k] F, ∃ (_ : Algebra F K) (D : A.parameters (Fin n))
      (N : A.points →+ (Fin n → K)), A.normalizedLog p D N ∧
      (∀ a, L (σ • a) = N a) ∧
      A.parameterValues (L := K) D 0 = 0 := by
  letI := modelAction A B e
  intro σ
  let twist : A.points →+ A.points :=
    { toFun := fun x => σ • x
      map_zero' := smul_zero σ
      map_add' := smul_add σ }
  let f := modelTwist A B e σ
  have dom (x : A.points) : pointSupport A.variety (twist x).toMul ∈ C.U ↔
      pointSupport A.variety x.toMul ∈ f ⁻¹ᵁ C.U := by
    change (σ • x).toMul.left (⊥ : PrimeSpectrum F) ∈ C.U ↔ _
    rw [modelTwist_point A B e]
    change (x.toMul.left ≫ f) ((galoisArrow σ).left (⊥ : PrimeSpectrum F)) ∈ C.U ↔ _
    rw [show (galoisArrow σ).left (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum F) from
      Subsingleton.elim (α := PrimeSpectrum F) _ _]
    rfl
  let D : A.parameters (Fin n) :=
    { U := f ⁻¹ᵁ C.U
      he := (dom 0).mp (by rw [map_zero]; exact C.he)
      coord := fun i => f.app C.U (C.coord i) }
  let emb := algebraMap F K
  let val := A.parameterValues (L := K) C
  let alg : Algebra F K := (emb.comp σ.toRingEquiv.toRingHom).toAlgebra
  have eq (x : A.points) : (letI := alg; A.parameterValues (L := K) D x) = val (twist x) := by
    unfold val AbelianVariety.parameterValues
    by_cases hx : pointSupport A.variety x.toMul ∈ D.U
    · rw [dif_pos hx,dif_pos ((dom x).mpr hx)]
      funext i
      have he : C.evalK (twist x).toMul ((dom x).mpr hx) i = σ (D.evalK x.toMul hx i) := by
        have hh : (twist x).toMul.left = (galoisArrow σ).left ≫ x.toMul.left ≫ f :=
          modelTwist_point A B e σ x
        have hmem : (twist x).toMul.left (⊥ : PrimeSpectrum F) ∈ C.U := (dom x).mpr hx
        change sectionValue C.U (C.coord i) (twist x).toMul.left hmem =
          σ (sectionValue C.U (C.coord i) (x.toMul.left ≫ f) hx)
        revert hmem
        rw [hh]
        intro hmem
        letI : Algebra F F := σ.toRingEquiv.toRingHom.toAlgebra
        exact sectionValue_fieldSpecMap (K := F) (L := F) C.U (C.coord i)
          (x.toMul.left ≫ f) hmem hx
      exact congrArg emb he.symm
    · rw [dif_neg hx,dif_neg ((dom x).not.mpr hx)]
  refine ⟨alg,D,L.comp twist,?_,fun _ => rfl,?_⟩
  · intro x
    obtain ⟨a,ha,lim⟩ := hn (twist x)
    refine ⟨a,ha,?_⟩
    intro m hm
    change Filter.Tendsto (fun i : ℕ => ((p : K)^i)⁻¹ •
      (letI := alg; A.parameterValues (L := K) D ((p^i) • ((m*a) • x)))) _ _
    simp only [eq,map_nsmul]
    exact lim m hm
  · refine (eq 0).trans ?_
    rw [map_zero]
    funext i
    unfold val AbelianVariety.parameterValues
    rw [dif_pos C.he]
    exact (congrArg emb (good.1 i)).trans (map_zero emb)

end
end Q484.Curve
