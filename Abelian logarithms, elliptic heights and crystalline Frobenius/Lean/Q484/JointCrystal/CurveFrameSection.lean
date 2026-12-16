import Q484.Readout.ChartOrbit
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {C : Over (Spec (.of K))} [GrpObj C]

noncomputable def curveFrameSection (U : C.left.Opens) (s : Γ(C.left,U))
    (y : fieldRows C L) : L :=
  if h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ U then sectionValue U s y.toMul.left h else 0

theorem curveFrameSection_smul (U : C.left.Opens) (s : Γ(C.left,U))
    (g : L ≃ₐ[K] L) (y : fieldRows C L) :
    curveFrameSection U s (g • y) = g (curveFrameSection U s y) := by
  by_cases h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ U
  · have h' : (g • y).toMul.left (⊥ : PrimeSpectrum L) ∈ U :=
      embedding_mem g.toRingEquiv.toRingHom U y.toMul.left h
    rw [curveFrameSection,curveFrameSection,dif_pos h',dif_pos h]
    exact sectionValue_embedding g.toRingEquiv.toRingHom U s y.toMul.left h
  · have h' : (g • y).toMul.left (⊥ : PrimeSpectrum L) ∉ U := by
      intro hk
      have back : (g⁻¹ • g • y).toMul.left (⊥ : PrimeSpectrum L) ∈ U :=
        embedding_mem (g⁻¹).toRingEquiv.toRingHom U (g • y).toMul.left hk
      rw [inv_smul_smul] at back
      exact h back
    rw [curveFrameSection,curveFrameSection,dif_neg h',dif_neg h,map_zero]

end Q484.JointCrystal
