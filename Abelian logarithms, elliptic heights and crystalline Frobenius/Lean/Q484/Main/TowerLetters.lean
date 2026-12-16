import Q484.Main.LevelCharacters
import Q484.Main.TowerInput
import Q484.Main.ReceivingSelection
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Spread Q484.Upper
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}

    {V : Type} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

/-- On a single level we retain the division relation over the division
field, the formula in every complex conjugate chart, and the bounded
algebraic coordinates at every receiving embedding. -/
theorem tower_letters (P : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (control : characterControl C params good P)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      exp (((m r ^ k : ℕ) : ℂ)⁻¹ • u))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (rows : receivingRows E e v C.U C.coord B k m D Q label) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ c : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)],
      letI : NumberField (D r) := towerNumberField K (D r)
      m r ^ k • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P ∧
      ∃ (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
        (hf : ∀ g : D r ≃ₐ[K] D r, g • (m r ^ k • Q r) = m r ^ k • Q r),
      levelCharacters C params good H a b₀ m₀ M₁ (Q r) (label r) hi ho hf ∧
      (∀ (g : D r ≃ₐ[K] D r) (x : FullGrid (Fin n) (m r ^ k)) (j : Option (Fin n)) (z : Fin n → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D r) Ω g))
          (gridBlock (Q r) (label r) x j) + exp (t.symm z) =
        exp (t.symm (gridLog period t u (fullGridPerm (label r) hi ho (Q r) hf g x) j + z))) ∧
      ∀ σ : D r →ₐ[K] L,
      ∃ (b : Fin n → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin n) (m r ^ k))),
        bad.card * (m r ^ k)^2 ≤ (n+1)*(2*c) * Nat.card (FullGrid (Fin n) (m r ^ k)) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
          receivingPoints E σ (label r (x + j • b)) + e (((j : L) / ((m r ^ k : ℕ) : L)) • v)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep C (Q r) (label r) x, ∀ j a,
          ‖σ (sectionValue C.U (C.coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ B := by
  obtain ⟨H,hH,a,b₀,m₀,M₁,hb,hM,letters⟩ := control
  obtain ⟨c,hc⟩ := tower_input E e v C B P period exp ker t u point labels data rows
  refine ⟨H,hH,a,b₀,m₀,M₁,hb,hM,c,?_⟩
  filter_upwards [hc] with r hr
  intro hN
  letI : NumberField (D r) := towerNumberField K (D r)
  obtain ⟨div,hi,ho,hf,tube,localRows⟩ := hr
  refine ⟨div,hi,ho,hf,?_,tube,localRows⟩
  intro d i map radius pos small
  exact letters (Q r) (label r) hi ho hf i map radius pos small div

end Q484.Main
