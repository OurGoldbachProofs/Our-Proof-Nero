import Q484.Readout.ArchPlaceRows
import Q484.Scales.Paper

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Scales

set_option maxHeartbeats 1800000 in
theorem archSequence {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : V) (hu : exp u = restrictPoints E.total (fieldPointArrow K ℂ) P)
    (m : ℕ → ℕ) (k : ℕ)
    (h : ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      0 < N ∧ ∀ [NeZero N], ∀ a : Fin N, ∃ bad : Finset (Fin n → ZMod N),
        bad.card * ⌊smoothR (m j)⌋₊ ^ 40 ≤ Fintype.card (Fin n → ZMod N) ∧
        ∀ x ∉ bad, ∀ z, ‖sectionAt C (C.coord z) (exp (((a.val : ℂ) / N) • u) +
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N x)‖ ≤
            B * ((8 * (smoothR (m j) ^ b)⁻¹)^r)⁻¹) :
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      let R := smoothR (m j)
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Fin N → Finset (Fin n → ZMod N),
          (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
          ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
            rowHeight C Q label x ψ.toRingHom ≤ max 2 (B * ((8 * (R ^ b)⁻¹)^r)⁻¹) := by
  obtain ⟨B, r, hB, hbr⟩ := h
  refine ⟨B, r, hB, ?_⟩
  filter_upwards [hbr] with b hb
  filter_upwards [hb] with j hj
  intro N R inst L _ _ ψ Q label hQ hinj
  refine archPlaceRows C e exp onto ker P u hu R _ ?_ ψ Q label hQ hinj
  intro a
  obtain ⟨bad, hcard, hgood⟩ := hj.2 a
  exact ⟨bad, by rw [Nat.card_eq_fintype_card]; exact hcard, hgood⟩

end Q484.Readout

