import Q484.Signed.KummerActual
import Q484.Signed.KummerSequence
import Q484.Signed.GaloisPoint
import Q484.Signed.GeometricPointComparison

namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 1800000 in
/-- Kummer exactness for the absolute Galois action on the actual point group.
The scheme comparison supplies divisibility of geometric points. -/
theorem kummerActualSequence (p : ℕ) [Fact p.Prime] [DecidableEq Ω]
    (E : WeierstrassCurve.Affine ℚ) [TopologicalSpace (Point (E.baseChange Ω))]
    [DiscreteTopology (Point (E.baseChange Ω))]
    (A : AbelianVariety ℚ) (t : geometricPointComparison A E)
    (milne : A.MilneFiniteFlat)
    {Places : Type*} {D : Places → Type*} [∀ v, Group (D v)]
    {L : Places → Type*} [∀ v, AddCommGroup (L v)] [∀ v, DistribMulAction (D v) (L v)]
    (res : ∀ v, D v →* Γ) (inc : ∀ v, Point (E.baseChange Ω) →+ L v) :
    let V := Point (E.baseChange Ω)
    let M := ↥(galoisPrimary p V)
    letI := weierstrassAction E Ω
    letI := galoisPrimaryAction p V Γ
    ∀ (S : AddSubgroup ((Γ → M) ⧸ (signedCoboundary Γ M).range))
      (Sha : AddSubgroup ((Γ → V) ⧸ (signedCoboundary Γ V).range)),
      (∀ v (g : D v) x, inc v (res v g • x) = g • inc v x) →
      (∀ b : Γ → M, QuotientAddGroup.mk b ∈ S ↔
        Continuous b ∧ (∀ g h : Γ, b (g*h) = b g + g • b h) ∧
          kummerLocallyTrivial res inc (fun g => (b g).val)) →
      (∀ c : Γ → V, QuotientAddGroup.mk c ∈ Sha ↔
        Continuous c ∧ (∀ g h : Γ, c (g*h) = c g + g • c h) ∧
          kummerLocallyTrivial res inc c ∧
          ∃ (n : ℕ) (z : V), ∀ g : Γ, p ^ n • c g = g • z - z) →
      ∃ (f : (E.Point ⊗[ℤ] kummerPrimary p) →+ S) (g : S →+ Sha),
        Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  let V := Point (E.baseChange Ω)
  letI := weierstrassAction E Ω
  letI := galoisPrimaryAction p V Γ
  letI := galoisPointContinuous E Ω
  refine fun S Sha equiv hS hSha => ?_
  exact kummerSequence (p := p) S Sha (galoisPrimary p V).subtype
    (weierstrassBasePoint E Ω) Subtype.val_injective (kummerPoint_injective E)
    (galoisPrimary_equivariant p V Γ) (galoisPrimary_range p V) (kummerPoint_rational E)
    (weierstrass_divide E A t milne p) res inc equiv hS hSha

end Q484.Signed



