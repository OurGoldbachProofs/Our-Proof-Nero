import Q484.Readout.FWTotal
import Q484.Readout.GridLogPhase
import Q484.Readout.TotalInputs
import Q484.PositiveSection.FWProduct

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem fwGrid {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {V I BIdx CIdx : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    {n g D d : ℕ} {P Q : ℝ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ E.ambientPoints ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))))
    (coord : I → Γ(A.variety.left,U)) (p : BIdx → Γ(A.variety.left,U)) (w : CIdx → Γ(A.variety.left,U))
    (hb : BoundAt K coord p w δ D d P Q)
    (hfw : section19 g coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)))
    (hg : growth19 coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ))) :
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
  obtain ⟨c,a₀,a₁,C₀,C₁,h₀,h₁,h⟩ := fwTotal E e exp onto ker t u hu hU δ s hs hbase coord p w hb hfw hg
  refine ⟨c,a₀,a₁,C₀,C₁,h₀,h₁,?_⟩
  filter_upwards [h] with b hb'
  intro R M hR hM
  obtain ⟨C,hC,hj⟩ := hb' R M hR hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hj] with j hj'
  intro N l _ mark r dir m L hL hm H hH eta B T S y z bad hy W hz hframe hw hsize
  let Y := {x : FullGrid (Fin n) N // x ∉ bad} × {v : Fin l → ℂ // ∀ k, ‖v k‖ = 1}
  obtain ⟨q,hd,hq,he⟩ := hj' (Y := Y)
    (σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree)))
    (fun a i => .inr (a,i)) m L hL hm H hH
    (fun x => z x.1.val x.2.val) (fun x a => (y x.1.val x.2.val a).toMul)
    (fun x => hy _ x.1.property _ x.2.property) W
    (fun x => hz _ x.1.property _ x.2.property)
    (fun x => hframe _ x.1.property _ x.2.property)
    (fun x a k => hw _ x.1.property _ x.2.property (.inr (a,.inr k))) hsize
  refine ⟨q,?_,?_,?_⟩
  · simpa only [Fintype.card_option,Fintype.card_fin] using hd
  · simpa only [Fintype.card_option,Fintype.card_fin] using hq
  intro x hx v hv
  have hpoint := he (⟨x,hx⟩,⟨v,hv⟩)
  simp only [Fintype.card_option,Fintype.card_fin] at hpoint
  exact hpoint

end Q484.Readout

