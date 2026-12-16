import Q484.Curve.MultiFactorDescent
import Q484.Curve.MixedContinuity
import Q484.Curve.MultiFactorOrbit

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ) (x : ∀ j, Fin (r j) → (A j).points)

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
attribute [local instance] schemePointZariski
set_option maxHeartbeats 1800000 in
theorem multiFactorFamilyLogs [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (ho : fixedOrthogonalFactors A G) (hi : fixedIndependentEndRows A r x G)
    (fixed : ∀ j i (σ : G), σ • x j i = x j i)
    (cont : ∀ σ : G, ∃ (baseIn τ : Spec (.of K) ⟶ Spec (.of K)), baseIn ≫ τ = 𝟙 _ ∧
      ∃ f : ∀ j, (A j).variety.left ⟶ (A j).variety.left,
      (∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ τ) ∧
      ∀ j (x : (A j).points), (σ • x).toMul.left = baseIn ≫ x.toMul.left ≫ f j)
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
    {d : J → ℕ} (D : ∀ j, (A j).parameters (Fin (d j))) (hg : ∀ j, (A j).goodParameters (D j))
    (log : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (D j) (log j)) :
    AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) => log s.1 (x s.1 s.2.1) s.2.2) := by
  let B := fun s : Σ j, Fin (r j) => A s.1
  obtain ⟨P,π,hπ,⟨h⟩⟩ := existsAbelianFamily B
  letI := mixedAction B P π h G
  have hp (σ : G) (t : P.points) (s : Σ j, Fin (r j)) :
      geomPointHom P (B s) (π s) (σ • t) = σ • geomPointHom P (B s) (π s) t :=
    congrArg Additive.ofMul (mixedAction_proj B P π h G σ t s)
  have hc (σ : G) : Continuous (fun t : P.points => σ • t) := by
    obtain ⟨baseIn,τ,hi',f,hf,act⟩ := cont σ
    exact mixedAction_continuous B P π h G σ baseIn τ hi' (fun s => f s.1)
      (fun s => hf s.1) (fun s => act s.1)
  exact multiFactorFixedLogs A r x G ho hi fixed P π h hp hc
    (mixedOrbit B P π h G hp (fun s t => orbit s.1 t.1)) ff polar main p hd D hg log hl

end
end Q484.Curve
