import Q484.Main.SelectedRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter
open scoped CategoryTheory.MonObj
namespace Q484.Main
variable {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)

/-- The same translate works for every multiple j at a given place.
The exceptional set may depend on j. -/
def receivingRows (k : ℕ) (m : ℕ → ℕ) (D : ℕ → IntermediateField K Ω)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)) : Prop :=
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ σ : D r →ₐ[K] L,
    ∃ b : Fin n → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + e (((j : L) / ((m r ^ k : ℕ) : L)) • v)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin n → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin n → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E Z Y B (receivingPoints E σ (label r x)) ∧
          rowBound E Z Y B (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E Z Y B (receivingPoints E σ (j • Q r + label r x))

/-- A uniform estimate on a marked point, before specifying the sequence
of levels or the embeddings of the division fields. -/
def uniformReceiving (p : ℕ) (P : E.points) : Prop :=
  ∀ (k : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y),
    receivingRows E e v Z Y B k m D Q label

end Q484.Main

