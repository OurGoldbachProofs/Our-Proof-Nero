import Q484.FourierCut.GridCenters
import Q484.FourierCut.GridOpen
import Q484.Tubes.GridFrame
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
open Q484.Scales Q484.PositiveSection MvPolynomial
attribute [local instance] sectionAlgebra

theorem good_grid_frame
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n m : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin m) K) (i : Fin m)
    (q : poly K i →ₐ[K] Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hq : ∀ r, q r = f.app (U K i) (chartEquiv K i r))
    (δ : Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (g : A.variety.left ⟶ space Idx K) (j : Idx)
    (hg : g ⁻¹ᵁ U K j = A.variety.left.basicOpen δ)
    (hne : A.variety.left.basicOpen δ ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ ≤ C.U)
    {M D : ℕ → ℕ} (h : PaperScale M D) {k : ℕ} (hk : 0 < k),
    ∃ (B T : ℝ) (r : ℕ), 1 ≤ B ∧ 1 ≤ T ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := M l ^ k
      let eta := (smoothR (M l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (M l)⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
        ∀ x ∉ bad, ∀ a,
          let p := exp (t.symm (gridLog e t u x a))
          (∀ z, ‖sectionAt C (C.coord z) (p + exp (t.symm 0))‖ ≤ B * ((8 * eta) ^ r)⁻¹) ∧
          ∀ w : Fin n → ℂ, ‖w‖ < eta / T →
            let y := p + exp (t.symm w)
            ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
              4 * eta ≤ ‖frame (fun l => q (X l))
                (ambientEval (f ⁻¹ᵁ U K i) (y.toMul ≫ E.projection)
                  (A.variety.left.basicOpen_le δ hy))‖ := by
  intro e t u f i q hq δ g j hg hne base C hC M D h k hk
  classical
  have hi : f ⁻¹ᵁ U K i ≠ ⊥ := by
    intro hu
    exact hne (bot_unique ((A.variety.left.basicOpen_le δ).trans hu.le))
  have hj : g ⁻¹ᵁ U K j ≠ ⊥ := by rw [hg]; exact hne
  have hC' : (E.projection.left ≫ g) ⁻¹ᵁ U K j ≤ C.U := by
    change E.projection.left ⁻¹ᵁ (g ⁻¹ᵁ U K j) ≤ C.U
    rw [hg]
    exact hC
  obtain ⟨B,r,hB,hb⟩ := good_grid_centers hexp hs e t u
    (fun _ : Fin 1 => g) (fun _ => j) (fun _ => hj) C 0 hC' h hk
  obtain ⟨T,hT,ht⟩ := Q484.Tubes.grid_frame hexp e t u f i q hq δ g j hg
  refine ⟨B,T,r,hB,hT,?_⟩
  filter_upwards [hb,grid_open hexp hs e t u f i hi h hk] with b hb' ho
  filter_upwards [hb',ho] with l hl hl'
  intro N eta
  obtain ⟨hn,heta,hle,hh⟩ := hl
  obtain ⟨_,_,_,hh'⟩ := hl'
  have hp : 0 < eta := by change 0 < 8 * eta at heta; linarith
  refine ⟨hn,hp,hle,?_⟩
  intro inst
  obtain ⟨s,hcs,hs'⟩ := hh
  obtain ⟨v,hcv,hv⟩ := hh'
  refine ⟨s ∪ v,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (Finset.card_union_le s v)).trans ?_
    rw [Nat.add_mul,two_mul]
    exact Nat.add_le_add hcs hcv
  intro x hx a p
  obtain ⟨hx₁,hx₂⟩ := not_or.mp (mt Finset.mem_union.mpr hx)
  obtain ⟨h₁,h₂⟩ := hs' x hx₁ a
  change 8 * eta ≤ 1 at hle
  exact ⟨h₂,ht x a eta hp (by linarith) (hv x hx₂ a) (h₁ 0)⟩

end Q484.FourierCut

