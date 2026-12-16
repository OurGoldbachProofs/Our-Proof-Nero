import Q484.Main.SelectedGrid
import Q484.Readout.CDEventual

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

include ac nf in
theorem galois_stability (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hd : d = Fintype.card (Fin k → Letter Idx))
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (C : ℝ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
      [∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l)]
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤ C * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : Idx → ℂ,
        tensorShear k x z ∈ equationSpace ℂ (F r) := by
  intro F P N W label B _ hB data upper
  obtain ⟨hy,hdiv⟩ := selected_moduli hb h
  obtain ⟨ρ, hreal, hρ⟩ := cd_eventual_window E R hdense cd Idx k N
    (fun r => window b r (j r)) hy hdiv L Q label data
  apply prime_stable k τ U v hd (h.mono fun _ hh => hh.stage) hb ha C
    (G := fun r => L r ≃ₐ[K] L r) B hB ρ hρ
  filter_upwards [hdiv,data,upper,hreal] with r hr hh hu he
  letI : NeZero (N r) := ⟨hr.1.ne'⟩
  have hf := divisionFixed E (N r) R (Q r) hh.1
  have heq : ρ r = fun l => galOrdered (hr.2 l) (label r) hh.2.1 hh.2.2 (Q r) hf k :=
    funext fun l => he l (hr.2 l) hh.2.1 hh.2.2 hf
  rw [heq]
  exact hu hr.2 hh.2.1 hh.2.2 hf

end Q484.Main

