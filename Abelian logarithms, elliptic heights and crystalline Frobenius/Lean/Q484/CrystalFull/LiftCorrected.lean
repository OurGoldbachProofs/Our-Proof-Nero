import Q484.CrystalFull.ResidueCurve
import Q484.CrystalFull.LiftField

namespace Q484.CrystalFull

/-- First adjust each embedding, then take one common subfield. We also
retain the generic graph after applying the very same adjustment. -/
theorem corrected_common_models {K k l I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I] [Field k] [Field l]
    (R : Subring K) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (s : R →+* l) (u : I → (k →+* l)) (v : k →+* l)
    (g : I → (R →+* R))
    (hg : ∀ i x a, s a = u i x → s (g i a) = v x)
    (W : I → WeierstrassCurve R) [∀ i, (W i).IsElliptic]
    (T : I → Bool × Bool → MvPolynomial Bool R)
    (C : I → WeierstrassCurve k) (D : I → Bool × Bool → MvPolynomial Bool k)
    (hW : ∀ i, (W i).map s = (C i).map (u i))
    (hT : ∀ i j, MvPolynomial.map s (T i j) = MvPolynomial.map (u i) (D i j)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F)),
        V.IsElliptic ∧ V.map (integralPart R F).subtype = (W i).map (g i) ∧
        (∀ j, MvPolynomial.map (integralPart R F).subtype (U j) = MvPolynomial.map (g i) (T i j)) ∧
        V.map (s.comp (integralPart R F).subtype) = (C i).map v ∧
        ∀ j, MvPolynomial.map (s.comp (integralPart R F).subtype) (U j) =
          MvPolynomial.map v (D i j) := by
  have good (i : I) : ((W i).map (g i)).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (W i).isUnit_Δ.map (g i)⟩
  letI : ∀ i, ((W i).map (g i)).IsElliptic := good
  obtain ⟨F,hF,hL,h⟩ := common_models R L (fun i => (W i).map (g i))
    (fun i j => MvPolynomial.map (g i) (T i j))
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨V,U,hV,hw,ht⟩ := h i
  obtain ⟨hc,hd⟩ := correct_model_graph s (u i) v (g i) (hg i)
    (W i) (C i) (T i) (D i) (hW i) (hT i)
  refine ⟨V,U,hV,hw,ht,?_,fun j => ?_⟩
  · rw [← WeierstrassCurve.map_map,hw,hc]
  · rw [← MvPolynomial.map_map,ht,hd]

end Q484.CrystalFull
