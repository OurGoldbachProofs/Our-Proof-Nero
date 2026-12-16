import Q484.Quant.Stability
import Q484.Upper.NodeData
import Q484.Upper.Galois
import Q484.Readout.CDEventual

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The upper input of prime_invariance, uniformly over the graphs.
Both the prime cutoff and the sampling degree are rounded up. -/
theorem node_orbit_event_upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus)
    {y β L a : ℝ} (ha : 0 < a) (hy : 0 < y) (hr : 0 < groupCount β y)
    (hp : ∀ p ∈ pool, y ≤ (p : ℝ))
    (models : ∀ z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act (groupCount β y) ⌈y⌉₊ z
        ((⌈stageD β L y⌉₊ : ℝ) ^ (-a)))) :
    ∀ z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
        (fun l => reduceRepresentation (hdv l) act) (groupCount β y) g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card ≤
        (Module.finrank ℚ F : ℝ) * stageD β L y ^ (-a) := by
  intro z
  obtain ⟨cert⟩ := models z
  have h := NodeOrbitData.upper e pool haux hdv eqns comp hc act (groupCount β y) ⌈y⌉₊ z
    ((⌈stageD β L y⌉₊ : ℝ) ^ (-a)) hr (Nat.ceil_pos.mpr hy)
    (fun p h => Nat.ceil_le.mpr (hp p h)) cert

  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hD : 0 < stageD β L y := Real.rpow_pos_of_pos hy _
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hD.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hD a)
    (Real.rpow_le_rpow hD.le (Nat.le_ceil _) ha.le)

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem quantitative_node_galois_stability (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (k : ℕ) (F : ℕ → Set (TensorWord Idx k → ℤ))
    (y : ℕ → ℝ) (bits N q : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (nhds 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β lam a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < lam) (hg : lam * β < a)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)) :
    let P := fun r => primeWindowSet ⌊y r⌋₊
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, 0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r) →
    (∀ᶠ r in atTop, q r ∣ N r) →
    ∀ (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
      [∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l)]
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        letI : NumberField (L r) := towerNumberField K (L r)
        letI : IsGalois K (L r) := towerGalois K (L r)
        Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
          (groupCount β (y r)) ⌈y r⌉₊ z ((⌈stageD β lam (y r)⌉₊ : ℝ) ^ (-a)))) →
      ∀ᶠ r in atTop, ∀ x : Idx → ℂ, ∀ v ∈ equationSpace ℂ (F r),
        tensorShear k x v ∈ equationSpace ℂ (F r) := by
  intro P W hdiv hq label B _ hB data models
  have hyt : Tendsto (fun i => ⌊y i⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hy
  obtain ⟨ρ, hreal, hρ⟩ := cd_eventual_window E R hdense cd Idx k N
    (fun i => ⌊y i⌋₊) hyt hdiv L Q label data
  apply window_stable k F y bits hy hbits hrows hb hb' hl hg (Module.finrank ℚ K)
    (G := fun r => L r ≃ₐ[K] L r) B hB ρ hρ
  filter_upwards [hdiv,hq,data,models,hreal,hy.eventually real_prime_window,
    hy.eventually (eventually_gt_atTop 0),
    hy.eventually (stage_fraction hb hl (show (0:ℝ) < 1 by norm_num) hg 1)]
    with r hr hq' hh hm he hp hy0 hc
  letI : NeZero (N r) := ⟨hr.1.ne'⟩
  letI : NumberField (L r) := towerNumberField K (L r)
  letI : IsGalois K (L r) := towerGalois K (L r)
  have hf := divisionFixed E (N r) R (Q r) hh.1
  have heq : ρ r = fun l => galOrdered (hr.2 l) (label r) hh.2.1 hh.2.2 (Q r) hf k :=
    funext fun l => he l (hr.2 l) hh.2.1 hh.2.2 hf
  rw [heq]
  have ht := node_orbit_event_upper (F := K) (K := L r) (β := β) (L := lam) (a := a)
    (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) hq' hr.2 (F r)
    (B r) (hB r) (globalOrdered (label r) hh.2.1 hh.2.2 (Q r) hf k)
    ((mul_pos hl hb).trans hg) hy0 hc.1 (fun p h => (hp.2.2 p h).1.le) (hm hq' hr.2 hh.2.1 hh.2.2 hf)
  simp only [globalOrdered_reduce] at ht
  exact ht

end Q484.Quant


