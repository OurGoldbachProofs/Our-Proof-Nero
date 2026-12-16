import Q484.Quant.Selected
import Q484.Quant.SampledGrid
import Q484.Quant.GaloisGrid
import Q484.Stopping.SamplingModulus
import Q484.Quant.WindowProduct
import Q484.Quant.SectionBudget
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : Idx → M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem QuantitativeInput.selected_grid (x : QuantitativeInput d u E₀ z)
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (p : ℕ) (hp : p.Prime) (hu₀ : 0 < u) (hu₁ : u = stoppingDimension (Fintype.card Idx) d)
    (b D : ℕ) (hf₀ : Fintype.card (Fin (Fintype.card Idx * d) → Letter Idx) ≤ b) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < d)
    {A₀ : ℝ} (hA : 1 ≤ A₀)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix Idx Idx ℂ) (hu : IsUnit U.det) (v : Idx → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∃ (j q : ℕ → ℕ),
    let k := Fintype.card Idx * d
    let y := fun n => x.powerStage A₀ n (j n)
    let Y := fun n => x.powerStage A₀ n (u-1)
    let F := fun n => powerForms k τ U v C (Y n) (x.powerStage A₀ n) (j n)
    let P := fun n => primeWindowSet ⌊y n⌋₊
    let m := fun n => sampledIndex (F n) (P n) (q n)
    let N := fun n => (m n)^k
    (∀ᶠ n in atTop, j n < u ∧
      Module.finrank ℂ (equationSpace ℂ (F n)) ≤ u - j n ∧
      ConditionedAt (fun _ : Fin k => (Sum.inl () : Letter Idx)) (sample k τ U v)
        (F n) (P n) p k (naturalLevel C (Y n) (j n)) (q n) ∧
      powerLevel C (Y n) (j n) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * powerLevel C (Y n) (j n)) ∧
    ∀ {a β lam : ℝ}, 0 < a → 0 < β → β < 1 → 0 < lam → lam * β < a →
    ∀ (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)),

    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)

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
        Nonempty (OrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
          (groupCount β (y r)) ⌈y r⌉₊ z (stageD β lam (y r) ^ (-a)))) →
      ∀ᶠ n in atTop,

      let n₀ := naturalLevel C (x.powerStage A₀ n (u - 1)) (j n)
      let S := equationSpace ℂ (F n)
      let Λ := ((∏ l ∈ P n, l : ℕ) : ℝ)

      Metric.infDist (sample k τ U v) (S : Set _) ≤ ((2:ℝ)^(n₀^5))⁻¹ ∧
      (∀ w : Idx → ℂ, ∀ t ∈ S, tensorShear k w t ∈ S) ∧
      Real.log 2 / 40 * y n ≤ Real.log Λ ∧ Real.log Λ ≤ 3 * y n ∧
      (∀ [NeZero (N n)] (haux : q n ∣ N n) (hdv : ∀ l : ↥(P n), l.val ∣ N n)
        (σ : (L n ≃ₐ[K] L n) →* CoordinateAut (TensorWord Idx k) (N n))
        (g : L n ≃ₐ[K] L n) (t : ∀ l : ↥(P n), B n l →ₗ[ZMod l.val] W n l),
        let V := equationSpace ℚ (F n) ⊓ LinearMap.ker (integralForm ℚ (x.c n))
        FrequencyBudget ((samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter Idx))
          (P n) haux hdv (fun p => pulledGraph (hB n p) (t p))).map
            (σ g).toAddEquiv.toAddMonoidHom)
          ((rationalLattice V).toAddSubgroup.map (reduceIntegral (N n))) (∏ l ∈ P n, l)) ∧
        coeffHeight (x.f n) ≤ (m n : ℝ) ∧
        Λ ^ (2*b) ≤ (m n : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ S ∧
        (∀ w : Fin k → Letter Idx,
          localPair 1 ((2:ℝ) ^ (-30 * ((m n : ℝ) *
            stageD β lam (y n) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection Idx M) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection Idx ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ (m n)^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) S (x.form n)
          (fun _ : Option (Idx → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet k τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^((m n)^4))⁻¹, ¬ TraceCongruences T := by
  let C := (uniform_stage_scale b u).choose
  have hC : 0 < C := (uniform_stage_scale b u).choose_spec.1
  have hScale : ScaleBound b u C := ⟨rfl,(uniform_stage_scale b u).choose_spec.2⟩
  have hsel := x.selected hr hu₀ hu₁ hA hτ U v p b hp hb hf₀ hC hScale
  obtain ⟨j,hj⟩ := choose_nat_eventually hsel
  obtain ⟨q,hq⟩ := choose_nat_eventually (hj.mono fun _ h => h.2)
  refine ⟨C,hC,hScale,j,q,?_⟩
  intro k y Y F P m N
  constructor
  · filter_upwards [hj,hq] with n h h'
    exact ⟨h.1,h'.1,h'.2.2.2.2⟩
  intro a β lam ha hβ hβ' hl hg L _ _ _ _ _ _ _ Q W label B _ hB data models
  obtain ⟨C',_,hScale',hgrid⟩ := x.sampled_grid E R hdense cd b D hb hd hr ha hA hβ hβ' hl hg hτ U hu v
  have hsame : C' = C := hScale'.1
  subst C'
  have htest := hgrid j (hj.mono fun _ h => h.1) 4 (by norm_num) F q L Q
    (hq.mono fun _ h => h.2.2.1) (hq.mono fun _ h => h.2.2.2.1)
    (hq.mono fun _ h => h.2.2.2.2.1.1) label B hB data models
  filter_upwards [hq,htest] with n h ht
  exact ⟨h.2.1,ht h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.2.1⟩

end Q484.Quant

