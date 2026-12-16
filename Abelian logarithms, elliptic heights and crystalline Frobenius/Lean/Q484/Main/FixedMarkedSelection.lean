import Q484.Main.SelectedGrowth
import Q484.Division.Normalization
import Q484.Readout.OrbitTower
import Q484.Upper.NodeGalois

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
theorem fixed_marked_selection (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hd : d = Fintype.card (Fin k → Letter Idx))
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a)
    (hMilne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : Q484.Division.milneMarkedField (A := A) Ω (E.project _ R) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      Q484.Division.fwDifferentBound K L T)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n)
    (u : V) (hu : exp u = towerPoints K Ω ℂ E.total
      (restrictPoints E.total (fieldPointArrow K Ω) R)) :
    let emb := towerPoints K Ω ℂ E.total
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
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
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        Q484.Division.unramifiedOutside K (L r) (S ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          Q484.Division.divisionBoundConstant K S * (m r : ℝ) ^
            (k * (Fintype.card Idx ^ 2 + Fintype.card Idx + 1 + 1))) ∧
      ∃ (Q : ∀ r, fieldRows E.total (L r))
        (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
        (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
        (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, emb (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ y, emb (towerPoints K (L r) Ω E.total (label r y)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ y, label r y = t) ∧
      ((∀ᶠ r in atTop,
        ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
          (hi : Function.Injective (label r))
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ x, label r x = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
          (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
          letI : NumberField (L r) := towerNumberField K (L r)
          letI : IsGalois K (L r) := towerGalois K (L r)
          Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
            (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)))) →
        ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : Idx → ℂ,
          tensorShear k x z ∈ equationSpace ℂ (F r)) := by
  intro emb F P m N W
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsGalois K Ω := { }
  have hpos : ∀ᶠ r in atTop, 0 < N r := (selected_moduli hb h).2.mono fun _ hr => hr.1
  obtain ⟨L,hfin,hnorm,avail,div,roots,size,exactField⟩ :=
    Q484.Division.level_family E R N hpos hMilne emb (complexTower_injective Ω E)
      (complex_torsion_of_milne Ω E hMilne) e exp onto ker
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI enum : ∀ r, Fintype (L r ≃ₐ[K] L r) := fun r => Fintype.ofFinite _
  have grow := selected_growth E R S hS hgood hFW hb h L size exactField
  have fields := marked_fields E R N L avail div
  obtain ⟨_,hdiv⟩ := selected_moduli hb h
  obtain ⟨Q,label,hQ,hl,data⟩ := marked_grid_choices E R N (fun r => ↥(L r)) emb
    (complexTower_injective Ω E) e exp onto ker u hu
    ((hdiv.and fields).mono fun _ hh => ⟨hh.1.1,hh.2.1,hh.2.2.1⟩)
    (fields.mono fun _ hh => hh.2.2)
  choose B hB using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  refine ⟨L,hfin,hnorm,enum,roots,size,exactField,grow,Q,label,B,hB,hQ,hl,data,?_⟩
  intro models
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : NeZero l.val := ⟨(primeWindow_mem l.property).2.2.ne_zero⟩
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  apply galois_stability E R hdense cd hd h hb ha (Module.finrank ℚ K : ℝ)
    (fun r => ↥(L r)) Q label B hB data
  apply node_galois_upper E h a hb (fun r => ↥(L r)) Q label B hB
  exact models

end Q484.Main
