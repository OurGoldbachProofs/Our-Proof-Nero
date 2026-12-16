import Q484.Curve.StollHighCp
import Q484.Curve.StollFirstOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem stollLowSimpleCp [CharZero F] [Algebra F ℂ] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (main : allPlacesAbelianLogarithm)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (period : ∀ i, ∃ (n : ℕ) (b : Basis (Fin n) F
      (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin)),
      Nonempty (SigmaExponential (modelBaseObject (Bfac i) F) b))
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (low : ∀ i, finrank ℤ (Bfac i).points <
      finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (C : Over (Spec (.of F))) (f : C ⟶ (modelBaseObject B₀ F).variety) [IsClosedImmersion f.left]
    (x : fieldSource F ⟶ C) (v : lieSpace C x) (hv : v ≠ 0)
    (u : lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin)
    (hu : invariantTangent u = (invariantTangent v ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f))
    (c : ℕ → Fin g → PadicComplex p) (h0 : c 0 = 0)
    (h1 : ∀ i, c 1 i = embedding (basis.repr u i)) :
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let G := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    let log := A.basisLog basis p (PadicComplex p)
    ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex p) (log '' (G : Set A.points))) c) 1 := by
  classical
  letI := embedding.toAlgebra
  let A := modelBaseObject B₀ F
  obtain ⟨chart,good,hc,_,_,_,_,_,bot,_⟩ := stollHighCp e B₀ Bfac basis p embedding orth
    complement main positive simple period P ρ h φ
  refine stollFirstOrderAt C A f chart good (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    (A.basisLog basis p (PadicComplex p)) (bot low) x v hv c h0 (lieParameterEquiv A chart good u) ?_ ?_
  · funext i
    exact (h1 i).trans (congrArg embedding (hc u i).symm)
  · rw [LinearEquiv.symm_apply_apply]
    exact hu

end Q484.Curve
