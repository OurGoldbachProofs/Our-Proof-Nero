import Q484.Geometry.ReceivingRegular
import Q484.Readout.WeightedGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Geometry
open Q484.Readout Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth
attribute [local instance] sectionAlgebra

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem receivingWeightedGrid {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ] {n : ℕ}
    (P : E.points)
    (hd : DenseRange (fun k : ℤ =>
      pointSupport A.variety (k • E.project (fieldSource K) P).toMul))
    (V : A.variety.left.Opens) (hne : Nonempty V)
    (haff : IsAffineOpen (E.projection.left ⁻¹ᵁ V))
    (Y : ρ → Γ(E.total.left,E.projection.left ⁻¹ᵁ V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) Y))
    (c : E.parameters (Fin n)) (good : E.goodParameters c) :
    ∃ (k : ℤ) (hx : pointSupport E.total (k • P).toMul ∈ E.projection.left ⁻¹ᵁ V),
    let C := receivingRegular E (E.projection.left ⁻¹ᵁ V) Y hx
    ∃ (a b m : ℕ) (M : ℝ), 0 < b ∧ 1 ≤ M ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
      (_ : ∀ x ψ, 0 < r x ψ) (_ : ∀ x ψ, r x ψ ≤ 1)
      (_ : ∀ x ψ, r x ψ ≤ 1 / (2 * (M * rowHeight C Q label x ψ ^ m))),
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      (∀ (τ : L →+* ℂ) (g : L ≃ₐ[K] L),
        (∀ x, r x (τ.comp g.toRingEquiv.toRingHom) = r (fullGridPerm label hi ho Q hf g x) τ) →
        ∀ x v, (∀ l, ‖v l‖ = 1) → z x (τ.comp g.toRingEquiv.toRingHom) v =
          z (fullGridPerm label hi ho Q hf g x) τ v) ∧
      ∀ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (J : ℕ),
      (∀ x, chartKeep C Q label x → IdealClears (I x) ((x.1.val : L) / N)) →
      (∀ x (hx : chartKeep C Q label x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) →
      ∀ x u, IntegralSeries (fun t : RowTests L d => t.1)
        (fun t l => (r x t.1 : ℂ) * t.2.val l) (I x) ((I x) ^ a * Ideal.span {(b : 𝓞 L)}) J 1
        (fun t => z x t.1 t.2.val u) := by
  obtain ⟨k,hx⟩ := receiving_multiple E P hd V hne
  exact ⟨k,hx, weightedGrid (receivingRegular E _ Y hx) haff c good
    (receivingRegular_gen E _ Y hx gen)⟩

end Q484.Geometry
