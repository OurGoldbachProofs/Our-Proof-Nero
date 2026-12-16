import Q484.Main.DivisionStability
import Q484.Division.Fields

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Readout Q484.Scales Q484.Upper Q484.Division

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

include ac nf in
theorem selected_growth (E : VectorExtension A) (R : E.points)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    (L : ℕ → IntermediateField K Ω)
    [∀ r, FiniteDimensional K (L r)] [∀ r, Normal K (L r)] :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    (∀ᶠ r in atTop, Module.finrank K (L r) ≤
      N r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1)) →
    (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
      N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
      L r = levelField (N r) Q ∧
      (L r).fixingSubgroup = divStabilizer K Ω (N r) Q) →
    ∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
      unramifiedOutside K (L r) (S ∪ (N r).primeFactors) ∧
      (Module.finrank ℚ (L r) : ℝ) + rootDiscr (L r) ≤
        divisionBoundConstant K S * (m r : ℝ) ^ (k * (Fintype.card Idx ^ 2 + Fintype.card Idx + 1 + 1)) := by
  intro F P m N size exactField
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsGalois K Ω := { }
  filter_upwards [(selected_moduli hb h).2,size,exactField] with r hr hs he
  letI : NumberField (L r) := towerNumberField K (L r)
  letI : IsGalois K (L r) := towerGalois K (L r)
  obtain ⟨Q,hQ,hl,hfix⟩ := he
  have hu := marked_level_unramified E R S hgood hr.1 Q hQ (L r) hl hfix
  have bound := division_bound_of_unramified K (L r) S (N r)
    (Fintype.card Idx ^ 2 + Fintype.card Idx + 1) hr.1 hs inferInstance hS hu (hFW (L r) _)
  refine ⟨hu,?_⟩
  rw [pow_mul, ← Nat.cast_pow]
  exact bound

end Q484.Main

