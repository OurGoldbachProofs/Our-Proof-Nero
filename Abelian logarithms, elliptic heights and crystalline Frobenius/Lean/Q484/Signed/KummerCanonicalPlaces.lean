import Q484.Signed.KummerCanonical
import Q484.Signed.KummerActualPlaces

namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 1800000 in
/-- Kummer exactness for the absolute Galois action on the actual point group.
The scheme comparison supplies divisibility of geometric points. -/
theorem kummerCanonicalPlaces (p : ℕ) [Fact p.Prime] [DecidableEq Ω]
    (E : WeierstrassCurve.Affine ℚ) [TopologicalSpace (Point (E.baseChange Ω))]
    [DiscreteTopology (Point (E.baseChange Ω))]
    (A : AbelianVariety ℚ) (t : geometricPointComparison A E)
    (milne : A.MilneFiniteFlat)
    {Places : Type*} {D : Places → Type*} [∀ v, Group (D v)]
    {L : Places → Type*} [∀ v, Field (L v)] [∀ v, Algebra ℚ (L v)] [∀ v, DecidableEq (L v)]
    (res : ∀ v, D v →* Γ) (act : ∀ v, D v →* (L v ≃ₐ[ℚ] L v))
    (emb : ∀ v, Ω →ₐ[ℚ] L v)
    (comm : ∀ v g x, emb v (res v g x) = act v g (emb v x)) :
    letI : ∀ v, DistribMulAction (D v) (kummerLocalPoints E (L v)) :=
      fun v => kummerLocalAction E (act v)
    let inc := fun v => kummerLocalInc E (emb v)
    let V := Point (E.baseChange Ω)
    let M := ↥(galoisPrimary p V)
    letI := weierstrassAction E Ω
    letI := galoisPrimaryAction p V Γ
    let S := kummerSelmerGroup res inc (galoisPrimary p V).subtype
    let Sha := kummerShaGroup res inc p
    ∃ (f : (E.Point ⊗[ℤ] kummerPrimary p) →+ S) (g : S →+ Sha),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  letI : ∀ v, DistribMulAction (D v) (kummerLocalPoints E (L v)) :=
    fun v => kummerLocalAction E (act v)
  let inc := fun v => kummerLocalInc E (emb v)
  let V := Point (E.baseChange Ω)
  letI := weierstrassAction E Ω
  letI := galoisPrimaryAction p V Γ
  haveI := galoisPointContinuous E Ω
  haveI := galoisPrimary_continuous p (Point (E.baseChange Ω)) Γ
  have eq := fun v => kummerLocalEquivariant E (res v) (act v) (emb v) (comm v)
  exact kummerActualPlaces p E A t milne res act emb comm
    (kummerSelmerGroup res inc (galoisPrimary p V).subtype) (kummerShaGroup res inc p)
    (kummerSelmerGroup_iff res inc _ eq (galoisPrimary_equivariant p V Γ))
    (kummerShaGroup_iff res inc eq p)

end Q484.Signed
