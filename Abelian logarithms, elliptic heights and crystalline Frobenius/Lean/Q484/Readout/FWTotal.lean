import Q484.Readout.TotalApproximation
import Q484.Readout.TotalInputs
import Q484.PositiveSection.FWProduct

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.PositiveSection Q484.Projection Matrix MvPolynomial
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem fwTotal {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    ∀ {J σ Y : Type} [Fintype J] (index : J → ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree) → σ)
      (m : J → Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ a k, ‖(m a k : ℂ)‖ ≤ L) →
    ∀ (H : J → (Fin n → ℂ) →ₗ[ℂ] ℂ), (∀ a y, H a (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m a i : ℂ) * y i) →
    let eta := (R j ^ b)⁻¹
    let B := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    let T := Real.exp (C₀ * L * (eta ^ a₀)⁻¹) + B * eta⁻¹ * (1/2 : ℝ)^(M j)
    let r := ∑ a, ∑ k, ‖(H a).comp ((e.trans t).toLinearMap.comp u) (Pi.single k 1)‖
    ∀ (z : Y → σ → ℂ) (y : Y → J → (Over.mk (fieldSpecMap K ℂ) ⟶ E.total))
      (hy : ∀ x a, (y x a).left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
      (W : ℝ),
      (∀ x a l, z x (index a l) = ambientEval _ (y x a) (hy x a)
        (totalCoords E hU δ s hs (localizedFamily δ p w) l)) →
      (∀ x a, 4 * eta ≤ ‖frame coord (ambientEval U (y x a ≫ E.projection)
        (A.variety.left.basicOpen_le δ (hy x a)))‖) →
      (∀ x a k, ‖z x (index a (.inr k))‖ ≤ W) → 8 * (r * W) ≤ (M j : ℝ) →
      ∃ q : MvPolynomial σ ℂ,
        q.totalDegree ≤ Fintype.card J * (D + d * (M j + 1) + 1 + 1) + M j ∧
        (∀ v, (∀ k, ‖v k‖ = 1) →
          ‖eval v q‖ ≤ (P * (B * (1 + eta⁻¹) * Q^(M j))) ^ Fintype.card J * Real.exp r) ∧
        ∀ x, ‖eval (z x) q - ∏ a, character e exp (m a) (Additive.ofMul (y x a))‖ ≤
          ((Fintype.card J : ℝ) * (B * eta⁻¹) * T ^ Fintype.card J * Real.exp (r * W) +
            2 * Real.exp (C₁ * L * (eta ^ a₁)⁻¹) ^ Fintype.card J) * (1/2 : ℝ)^(M j) := by
  obtain ⟨c,a₀,C₀,hC₀,hp⟩ := hfw.product hg hb
  obtain ⟨a₁,C₁,hC₁,hgrowth⟩ := hg
  refine ⟨c,a₀,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [hp] with b hb'
  intro R M hR hM
  obtain ⟨C,hC,hj⟩ := hb' R M hR hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hj,hR.eventually (eventually_gt_atTop 0)] with j hj' hr
  intro J σ Y _ index m L hL hm H hH eta B T r z y hy W hz hframe hw hsize
  let φ := fun a x => ambientEval U (y x a ≫ E.projection) (A.variety.left.basicOpen_le δ (hy x a))
  have heta : 0 < eta := inv_pos.mpr (pow_pos hr _)
  have inp := fun x a => totalInputs E hU δ s hs p w (y x a) (hy x a) (index a) (z x) (hz x a)
  obtain ⟨q,hd,hq,he⟩ := hj' (fun a k => index a (.inl k)) m L hL hm z φ (fun _ => True)
    (fun a x _ => ⟨(inp x a).1,hframe x a,(inp x a).2.1⟩)
  have hB : 0 ≤ B := by unfold B; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hf (x : Y) : ‖∏ a, character e exp (m a) (E.chartLiftPoint hU hbase s hs (φ a x))‖ ≤
      Real.exp (C₁ * L * (eta ^ a₁)⁻¹) ^ Fintype.card J := by
    rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ =>
      hgrowth (m a) L eta (zero_le_one.trans hL) heta (hm a) (φ a x)
        ((show eta ≤ 4 * eta by linarith).trans (hframe x a)))
  obtain ⟨q',hd',hq',he'⟩ := totalApproximation E e exp onto ker t H m hH u hu
    (fun a k => index a (.inr k)) z hU δ s hs hbase y hy (fun x a => (inp x a).2.2) q (M j)
    (H₀ := (Fintype.card J : ℝ) * (B * eta⁻¹) * T ^ Fintype.card J)
    (by positivity) hq hw hf (fun x => he x trivial) hsize
  exact ⟨q',hd'.trans (Nat.add_le_add_right hd _),hq',he'⟩

end Q484.Readout



