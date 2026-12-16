import Q484.Curve.MultiFactorFamily
import Q484.Curve.RationalBasisLogs
import Q484.Curve.MixedContinuity
import Q484.Curve.MultiFactorOrbit

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open Module
open scoped TensorProduct Classical CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ)

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]

set_option maxHeartbeats 1800000 in
theorem familyBasisLogs [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (ho : fixedOrthogonalFactors A G)

    (cont : ∀ σ : G, ∃ (baseMap τ : Spec (.of K) ⟶ Spec (.of K)), baseMap ≫ τ = 𝟙 _ ∧
      ∃ f : ∀ j, (A j).variety.left ⟶ (A j).variety.left,
      (∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ τ) ∧
      ∀ j (x : (A j).points), (σ • x).toMul.left = baseMap ≫ x.toMul.left ≫ f j)
    (orbit : ∀ i j (f : (A i).variety ⟶ (A j).variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints (A i) (A j) f))).Finite ∧
      ∀ σ : G, ∃ (g : (A i).variety ⟶ (A j).variety) (_ : IsMonHom g),
        mapPoints (A i) (A j) g = conjugateAdd σ (mapPoints (A i) (A j) f))
    (ff : ∀ P : AbelianVariety K, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] [NormedAlgebra ℚ_[p] L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {d : J → ℕ} (C : ∀ j, (A j).parameters (Fin (d j))) (hg : ∀ j, (A j).goodParameters (C j))
    (log : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (C j) (log j))
    {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]
    (v : ∀ j, (A j).points →+ V j)
    (c : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f],
      (∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t) → D j)
    (act : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f]
      (e : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
      (z : (A j).points),
      v j (geomPointHom (A j) (A j) f z) = c j f e • v j z)
    (faithful : ∀ j (f g : (A j).variety ⟶ (A j).variety) [IsMonHom f] [IsMonHom g],
      ∀ (ef : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
        (eg : ∀ (σ : G) t, geomPointHom (A j) (A j) g (σ • t) = σ • geomPointHom (A j) (A j) g t),
      c j f ef = c j g eg → geomPointHom (A j) (A j) f = geomPointHom (A j) (A j) g)
    [∀ j, Module ℚ (V j)] {B : J → Type*} [∀ j, AddCommGroup (B j)]
    (P : ∀ j, Basis (Fin (r j)) (D j) (V j))
    (localLog : ∀ j, V j →+ (Fin (d j) → L))
    (incl : ∀ j, B j →+ (A j).points) (fixed : ∀ j b (σ : G), σ • incl j b = incl j b)
    (e : ∀ j, (ℚ ⊗[ℤ] B j) ≃ₗ[ℚ] V j)
    (rep : ∀ j b, v j (incl j b) = e j (rationalTensor (B j) b))
    (compat : ∀ j b, log j (incl j b) = localLog j (v j (incl j b))) :
    AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) =>
      localLog s.1 (P s.1 s.2.1) s.2.2) := by
  refine rationalBasisLogs A r d G P v log localLog ?_ ?_
  · intro j i
    obtain ⟨n,hn,b,hb⟩ := rationalBasisRepresentatives (e j) (P j i)
    exact ⟨n,hn,incl j b,fixed j b,(rep j b).trans hb,compat j b⟩
  · intro x fx hi
    have indep := fixedIndependentEndRows_of_linearIndependent A r x G v c act faithful hi
    exact multiFactorFamilyLogs A r x G ho indep fx cont orbit ff polar main p hd C hg log hl

end
end Q484.Curve

