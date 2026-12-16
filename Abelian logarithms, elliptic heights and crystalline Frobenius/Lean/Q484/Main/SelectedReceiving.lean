import Q484.Main.ReceivingTranslation

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry Q484.Division Q484.Readout
variable {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K Ω]
    [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    {A : AbelianVariety K} (E : VectorExtension A) {d p k : ℕ}
set_option maxHeartbeats 1800000

/-- At the selected levels the p-adic split holds for all prolongations
and rows at once. Neither the analytic radius nor the mark depends on r. -/
theorem selected_receiving (hM : A.MilneFiniteFlat) (hp : p.Prime)
    (P : E.points) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
    (hs : ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : L)⁻¹ • v) = restrictPoints E.total (fieldPointArrow K L) P ∧
        ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v))
    (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y) :
    ∀ᶠ r in atTop, ∀ σ : D r →ₐ[K] L,
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : L) / ((m r ^ k : ℕ) : L)) • v)) ∧
      ∀ (j : ℕ) (Y : E.ambientPoints L),
        m r ^ k • Y = j • restrictPoints E.total (fieldPointArrow K L) P →
        ∃! x, Y = receivingPoints E σ (label r x) + exp (((j : L) / ((m r ^ k : ℕ) : L)) • v) := by
  filter_upwards [hm,hfield,data] with r hr hd hdata
  obtain ⟨Q₀,_,heq,_⟩ := hd
  obtain ⟨hq,hi,ho⟩ := hdata
  have prime : ¬ p ∣ m r ^ k := fun h => hr.2 (hp.dvd_of_dvd_pow h)
  exact receiving_translation E hM hr.1 P v exp (hs _ prime).1 (hs _ prime).2
    (D r) Q₀ heq (Q r) (label r) hq hi ho

end Q484.Main
