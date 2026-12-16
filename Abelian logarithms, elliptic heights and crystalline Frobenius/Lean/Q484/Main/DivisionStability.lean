import Q484.Main.MarkedStability
import Q484.Division.Family
import Q484.Readout.MarkedFields

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

include ac nf in
theorem division_stability (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hd : d = Fintype.card (Fin k → Letter Idx))
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a)
    (hMilne : A.MilneFiniteFlat)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n)
    (u : V) (hu : exp u = towerPoints K Ω ℂ E.total
      (restrictPoints E.total (fieldPointArrow K Ω) R)) :
    let emb := towerPoints K Ω ℂ E.total
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∃ (L : ℕ → IntermediateField K Ω)
      (_fin : ∀ r, FiniteDimensional K (L r)) (_norm : ∀ r, Normal K (L r))
      (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
      letI : ∀ r, FiniteDimensional K (L r) := _fin
      letI : ∀ r, Normal K (L r) := _norm
      letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := _enum
      (∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r) ∧
      (∀ᶠ r in atTop, Module.finrank K (L r) ≤
        N r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1)) ∧
      (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        L r = Q484.Division.levelField (N r) Q ∧
        (L r).fixingSubgroup = Q484.Division.divStabilizer K Ω (N r) Q) ∧
      ((∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r) →
        ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
          (Q : fieldRows E.total (L r)) (label : (Idx → ZMod (N r)) →+ fieldRows E.total (L r)),
          emb (towerPoints K (L r) Ω E.total Q) = exp ((N r : ℂ)⁻¹ • u) →
          (∀ y, emb (towerPoints K (L r) Ω E.total (label y)) =
            periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) →
          ∀ (hi : Function.Injective label)
            (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ x, label x = t)
            (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q) = N r • Q)
            (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
            (hB : ∀ l : ↥(P r), IsCompl (W r l) (B l))
            (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] W r l),
            letI : NumberField (L r) := towerNumberField K (L r)
            letI : IsGalois K (L r) := towerGalois K (L r)
            Nonempty (OrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
              (F r) B hB (globalOrdered label hi ho Q hf k)
              (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)))) →
        ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : Idx → ℂ,
          tensorShear k x z ∈ equationSpace ℂ (F r)) := by
  intro emb F P N W
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsGalois K Ω := { }
  have hpos : ∀ᶠ r in atTop, 0 < N r := (selected_moduli hb h).2.mono fun _ hr => hr.1
  obtain ⟨L,hfin,hnorm,avail,div,roots,size,exactField⟩ :=
    Q484.Division.level_family E R N hpos hMilne emb (complexTower_injective Ω E)
      (complex_torsion_of_milne Ω E hMilne) e exp onto ker
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI enum : ∀ r, Fintype (L r ≃ₐ[K] L r) := fun r => Fintype.ofFinite _
  refine ⟨L,hfin,hnorm,enum,roots,size,exactField,?_⟩
  exact marked_stability E R hdense cd hd h hb ha (fun r => ↥(L r)) emb
    (complexTower_injective Ω E) e exp onto ker u hu (marked_fields E R N L avail div)

end Q484.Main

