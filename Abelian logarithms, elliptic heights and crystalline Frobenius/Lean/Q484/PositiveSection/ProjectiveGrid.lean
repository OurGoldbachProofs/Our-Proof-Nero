import Q484.Readout.FWGrid
import Q484.PositiveSection.ProjectiveInputs
import Q484.Geometry.KernelLift
import Q484.Projection.Conclusion

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem projectiveGrid {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    (externalFW : fanWan84 A emb i q)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hb : SectionBounds K (fun k => q (X k)) p w δ) :
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∃ (D d : ℕ) (P Q : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q ∧ (∀ v, exp (e (u v)) = E.ambientKernel ℂ v) ∧
    ∃ (c a₀ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ {N l : ℕ} [NeZero N] (mark : V) (r : ℝ)
      (dir : Option (Fin n) → Fin n ↪ Fin l)
      (m : Option (Fin n) → Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ a k, ‖(m a k : ℂ)‖ ≤ L) →
    ∀ (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ), (∀ a y, H a (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m a i : ℂ) * y i) →
    let eta := (R j ^ b)⁻¹
    let B := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    let T := Real.exp (C₀ * L * (eta ^ a₀)⁻¹) + B * eta⁻¹ * (1/2 : ℝ)^(M j)
    let S := ∑ a, ∑ k, ‖(H a).comp ((e.trans t).toLinearMap.comp u) (Pi.single k 1)‖
    let y := fun (x : FullGrid (Fin n) N) (v : Fin l → ℂ) a =>
      exp (t.symm (gridLog e t mark x a)) + exp (t.symm (fun k => (r : ℂ) * v (dir a k)))
    ∀ (z : FullGrid (Fin n) N → (Fin l → ℂ) →
        Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree)) → ℂ)
      (bad : Finset (FullGrid (Fin n) N))
      (hy : ∀ x ∉ bad, ∀ v, (∀ k, ‖v k‖ = 1) → ∀ a, (y x v a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) (W : ℝ),
      (∀ x (hx : x ∉ bad) v (hv : ∀ k, ‖v k‖ = 1) a i, z x v (.inr (a,i)) =
        ambientEval _ (y x v a).toMul (hy x hx v hv a)
          (totalCoords E hU δ s hs (localizedFamily δ p w) i)) →
      (∀ x (hx : x ∉ bad) v (hv : ∀ k, ‖v k‖ = 1) a, 4 * eta ≤ ‖frame coord
        (ambientEval U ((y x v a).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ (hy x hx v hv a)))‖) →
      (∀ x ∉ bad, ∀ v, (∀ k, ‖v k‖ = 1) → ∀ i, ‖z x v i‖ ≤ W) → 8 * (S * W) ≤ (M j : ℝ) →
      ∃ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))) ℂ,
        q.totalDegree ≤ (n+1) * (D + d * (M j + 1) + 1 + 1) + M j ∧
        (∀ v, (∀ k, ‖v k‖ = 1) →
          ‖eval v q‖ ≤ (P * (B * (1 + eta⁻¹) * Q^(M j))) ^ (n+1) * Real.exp S) ∧
        ∀ x ∉ bad, ∀ v, (∀ k, ‖v k‖ = 1) →
          ‖eval (z x v) q - ∏ a, character e exp (m a) (y x v a)‖ ≤
          (((n+1 : ℕ) : ℝ) * (B * eta⁻¹) * T ^ (n+1) * Real.exp (S * W) +
            2 * Real.exp (C₁ * L * (eta ^ a₁)⁻¹) ^ (n+1)) * (1/2 : ℝ)^(M j) := by
  intro V U hU coord g
  obtain ⟨D,d,P,Q,u,hP,hQ,hu,hb',hbase,hfw,hg⟩ :=
    projectiveInputs E e exp hexp onto ker emb i he hi q hq s hs externalFW δ p w hb
  exact ⟨D,d,P,Q,u,hP,hQ,hu,
    fwGrid E e exp onto ker t u hu hU δ s hs hbase coord p w hb' hfw hg⟩

end Q484.PositiveSection
