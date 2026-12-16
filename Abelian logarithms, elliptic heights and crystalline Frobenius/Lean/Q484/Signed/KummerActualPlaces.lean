import Q484.Signed.KummerActualSequence

namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

noncomputable section
variable {D L : Type*} [Group D] [Field L] [Algebra ℚ L] [DecidableEq L]
    (E : WeierstrassCurve.Affine ℚ)

abbrev kummerLocalPoints (F : Type*) [Field F] [Algebra ℚ F] :=
  Point (E.baseChange F)

def kummerLocalAction (act : D →* (L ≃ₐ[ℚ] L)) :
    DistribMulAction D (kummerLocalPoints E L) where
  smul g := Point.map (W' := E) (act g).toAlgHom
  one_smul := by
    intro P
    change Point.map (W' := E) (act 1).toAlgHom P = P
    rw [map_one]
    cases P <;> rfl
  mul_smul := by
    intro g h P
    change Point.map (W' := E) (act (g*h)).toAlgHom P =
      Point.map (W' := E) (act g).toAlgHom (Point.map (W' := E) (act h).toAlgHom P)
    rw [map_mul]
    cases P <;> rfl
  smul_zero g := map_zero (Point.map (W' := E) (act g).toAlgHom)
  smul_add g := map_add (Point.map (W' := E) (act g).toAlgHom)

def kummerLocalInc [DecidableEq Ω] (emb : Ω →ₐ[ℚ] L) :
    Point (E.baseChange Ω) →+ kummerLocalPoints E L := Point.map (W' := E) emb

theorem kummerLocalEquivariant [DecidableEq Ω] (res : D →* Γ)
    (act : D →* (L ≃ₐ[ℚ] L)) (emb : Ω →ₐ[ℚ] L)
    (comm : ∀ g x, emb (res g x) = act g (emb x)) :
    letI := weierstrassAction E Ω
    letI := kummerLocalAction E act
    ∀ (g : D) x, kummerLocalInc E emb (res g • x) = g • kummerLocalInc E emb x := by
  refine fun g x => ?_
  change Point.map (W' := E) emb (Point.map (W' := E) (res g).toAlgHom x) =
    Point.map (W' := E) (act g).toAlgHom (Point.map (W' := E) emb x)
  cases x with
  | zero => rfl
  | some x y h =>
    simp only [Point.map_some, Point.some.injEq]
    exact ⟨comm g x, comm g y⟩

end

set_option maxHeartbeats 1800000 in
/-- Kummer exactness for the absolute Galois action on the actual point group.
The scheme comparison supplies divisibility of geometric points. -/
theorem kummerActualPlaces (p : ℕ) [Fact p.Prime] [DecidableEq Ω]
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
    ∀ (S : AddSubgroup ((Γ → M) ⧸ (signedCoboundary Γ M).range))
      (Sha : AddSubgroup ((Γ → V) ⧸ (signedCoboundary Γ V).range)),

      (∀ b : Γ → M, QuotientAddGroup.mk b ∈ S ↔
        Continuous b ∧ (∀ g h : Γ, b (g*h) = b g + g • b h) ∧
          kummerLocallyTrivial res inc (fun g => (b g).val)) →
      (∀ c : Γ → V, QuotientAddGroup.mk c ∈ Sha ↔
        Continuous c ∧ (∀ g h : Γ, c (g*h) = c g + g • c h) ∧
          kummerLocallyTrivial res inc c ∧
          ∃ (n : ℕ) (z : V), ∀ g : Γ, p ^ n • c g = g • z - z) →
      ∃ (f : (E.Point ⊗[ℤ] kummerPrimary p) →+ S) (g : S →+ Sha),
        Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  letI : ∀ v, DistribMulAction (D v) (kummerLocalPoints E (L v)) :=
    fun v => kummerLocalAction E (act v)
  refine fun S Sha hS hSha => ?_
  exact kummerActualSequence p E A t milne res (fun v => kummerLocalInc E (emb v)) S Sha
    (fun v => kummerLocalEquivariant E (res v) (act v) (emb v) (comm v)) hS hSha

end Q484.Signed
