import Q484.Quant.GaloisStable
import Q484.Quant.UniformJoint
import Q484.Quant.MovingStage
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
theorem QuantitativeInput.galois_grid (x : QuantitativeInput d u E₀ z)
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (b D : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < d)
    {a A₀ β lam : ℝ} (ha : 0 < a) (hA : 1 ≤ A₀) (hβ : 0 < β) (hβ' : β < 1)
    (hl : 0 < lam) (hg : lam * β < a)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix Idx Idx ℂ) (hu : IsUnit U.det) (v : Idx → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∀ (j : ℕ → ℕ), (∀ᶠ n in atTop, j n < u) →
    let k := Fintype.card Idx * d
    let y := fun n => x.powerStage A₀ n (j n)
    ∀ (H : ℝ), 0 ≤ H →
    ∀ (F : ℕ → Set (TensorWord Idx k → ℤ)) (N q : ℕ → ℕ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)),
    (∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ x.rowBits A₀ H i (j i)) →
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
        Nonempty (OrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
          (groupCount β (y r)) ⌈y r⌉₊ z (stageD β lam (y r) ^ (-a)))) →
      ∀ᶠ n in atTop,
      let m₀ := powerLevel C (x.powerStage A₀ n (u - 1)) (j n)
      let n₀ := naturalLevel C (x.powerStage A₀ n (u - 1)) (j n)
      let S := equationSpace ℂ (F n)
      ∀ (m : ℕ) (Λ : ℝ), m₀ ≤ (m : ℝ) → (m : ℝ) ≤ 2 * m₀ →
      0 < Λ → y n ≤ Real.log Λ → Real.log Λ ≤ 3 * y n →
      Metric.infDist (sample k τ U v) (S : Set _) ≤ ((2:ℝ)^(n₀^5))⁻¹ →
      (∀ w : Idx → ℂ, ∀ t ∈ S, tensorShear k w t ∈ S) ∧
        coeffHeight (x.f n) ≤ (m : ℝ) ∧
        Λ ^ (2*b) ≤ (m : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ S ∧
        (∀ w : Fin k → Letter Idx,
          localPair 1 ((2:ℝ) ^ (-30 * ((m : ℝ) *
            stageD β lam (y n) ^ ((1 + x.θ) * a))))
            (pureCoordinates _ (jetDirection Idx M) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection Idx ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ m^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) S (x.form n)
          (fun _ : Option (Idx → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet k τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^(m^4))⁻¹, ¬ TraceCongruences T := by
  obtain ⟨C,hC,hScale,hgrid⟩ := x.uniform_joint_grid b D hb hd hr ha hA hβ hβ' hl hτ U hu v
  refine ⟨C,hC,hScale,?_⟩
  intro j hj k y H hH F N q L _ _ _ _ _ _ _ Q hrows P W hdiv hq label B _ hB data models
  have hk := Nat.mul_pos (Fintype.card_pos (α := Idx)) hr
  obtain ⟨hy,hbits⟩ := x.moving_stage (by exact_mod_cast hk) hA hH j hj
  have hstable := quantitative_galois_stability E R hdense cd k F y
    (fun n => x.rowBits A₀ H n (j n)) N q hy hbits hrows hβ hβ' hl hg
    L Q hdiv hq label B hB data models
  filter_upwards [hj,hstable,hgrid] with n hn hs ht
  intro _ _ S m Λ hm hm' hp hl' hu' hc
  exact ⟨hs, ht (j n) (Finset.mem_range.mpr hn) m Λ S hm hm' hp hl' hu' hs hc⟩

end Q484.Quant


