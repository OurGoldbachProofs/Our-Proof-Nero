import Q473Plus.WordFieldsSymplectic
import Q473Plus.Exact.RealizationDigits
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

/-- Adelic full image in symplectic Tate coordinates, the existence part of
Landesman–Swaminathan–Tao–Xu, ANT 13 (2019), Corollary 1.7. The factors
at nonprime indices can be trivial. -/
def FullSymplecticExistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ (A : AbelianVariety ℚ), A.dim = n ∧
    ∃ (F : ℕ → Type) (_ : ∀ i, Group (F i)) (_ : ∀ i, TopologicalSpace (F i))
      (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ∀ i, F i),
      Continuous ρ ∧ Function.Surjective ρ ∧
      ∀ (l : ℕ) [Fact l.Prime], ∃ (C : LayerCoordinates l (Fin (2*n)) A.Points)
        (b : F l →* blockGSp ℤ_[l] n), Function.Surjective b ∧ Continuous b ∧
          ((wordEmbed ℤ_[l] n).comp b).comp ((Pi.evalMonoidHom F l).comp ρ) =
            LayerCoordinates.representation (Gal ℚ) C

theorem prescribed_periodic_words
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition) (full : FullSymplecticExistence)
    (p : ℕ) [Fact p.Prime]
    (external : ∀ n, uniformMatrixExponential p n (weightOperator p n))
    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q) (changes : ∃ i j, w i ≠ w j) :
    ∃ u n : ℕ, Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      block w 0 q * n = (2 ^ q - 1) * u ∧
      ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨u,n,cop,hu,hun,frac⟩ := reduced_word bits period hq changes
  obtain ⟨_,hn⟩ := denominator hq hu hun cop frac
  obtain ⟨A,dim,F,gr,top,ρ,cont,sur,places⟩ := full n hn
  refine ⟨u,n,cop,hu,hun,frac,A,dim,?_⟩
  intro r large hr
  obtain ⟨E,fin,run⟩ := word_fields_symplectic analytic bits period hq cop hu hun hr frac large
    quotients A dim poincare ρ cont sur places (external n)
  letI : NumberField ↥E := NumberField.of_module_finite ℚ E
  exact ⟨E,fin,inferInstance,run⟩
end Q473Plus
