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
theorem QuantitativeInput.sampled_grid (x : QuantitativeInput d u E₀ z)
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
    ∀ (F : ℕ → Set (TensorWord Idx k → ℤ)) (q : ℕ → ℕ)
    , let P := fun n => primeWindowSet ⌊y n⌋₊
    let m := fun n => sampledIndex (F n) (P n) (q n)
    let N := fun n => (m n)^k
    ∀ (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)),
    (∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ x.rowBits A₀ H i (j i)) →

    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, 0 < Module.finrank ℤ (integralSolutions (F r))) →
    (∀ᶠ r in atTop, Nat.Prime (q r)) →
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
      let Λ := ((∏ l ∈ P n, l : ℕ) : ℝ)
      m₀ ≤ (m n : ℝ) → (m n : ℝ) ≤ 2 * m₀ →
      Metric.infDist (sample k τ U v) (S : Set _) ≤ ((2:ℝ)^(n₀^5))⁻¹ →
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
  obtain ⟨C,hC,hScale,hgrid⟩ := x.galois_grid E R hdense cd b D hb hd hr ha hA hβ hβ' hl hg hτ U hu v
  refine ⟨C,hC,hScale,?_⟩
  intro j hj k y H hH F q P m N L _ _ _ _ _ _ _ Q hrows W hw hprime label B _ hB data models
  have hk := Nat.mul_pos (Fintype.card_pos (α := Idx)) hr
  obtain ⟨hy,_⟩ := x.moving_stage (by exact_mod_cast hk) hA hH j hj
  have hmod : ∀ᶠ r in atTop, (0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r) ∧ q r ∣ N r := by
    filter_upwards [hw,hprime] with r hrank hpr
    obtain ⟨hn,hqn,hdv,_⟩ := sampling_modulus (P r) (q r)
      (Module.finrank ℤ (integralSolutions (F r))) k
      (fun _ hp => (primeWindow_mem hp).2.2) hpr hrank hk
    exact ⟨⟨hn,hdv⟩,hqn⟩
  have hdiv := hmod.mono fun _ h => h.1
  have hq := hmod.mono fun _ h => h.2
  have htest := hgrid j hj H hH F N q L Q hrows hdiv hq label B hB data models
  have hn0 : Tendsto (fun n => naturalLevel C (x.powerStage A₀ n (u-1)) (j n)) atTop atTop := by
    have hpos : 0 < u := by obtain ⟨n,hn⟩ := hj.exists; omega
    have ht := x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u - 1 < u by omega)
    apply tendsto_atTop.mpr
    intro a
    have hh : ∀ᶠ n in atTop, ∀ i ∈ Finset.range u,
        a ≤ naturalLevel C (x.powerStage A₀ n (u-1)) i :=
      (eventually_all_finset _).mpr fun i _ =>
        ((naturalLevel_tendsto hC i).comp ht).eventually (eventually_ge_atTop a)
    exact (hh.and hj).mono fun n h => h.1 _ (Finset.mem_range.mpr h.2)
  filter_upwards [htest,hy.eventually window_product,hy.eventually (eventually_ge_atTop 0),
    hn0.eventually (x.section_budget hτ U hu.ne_zero v 1)] with n ht hp hy0 hsec
  intro M₀ n₀ S Λ hlo hhi hc
  have hh : 0 < Λ := hp.1
  have hlog : Real.log Λ ≤ 3 * y n := hp.2.2
  let R' := max Λ (Real.exp (y n))
  have hr' : 0 < R' := hh.trans_le (le_max_left _ _)
  have h1 : y n ≤ Real.log R' := (Real.log_exp (y n)).symm.le.trans
    (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))
  have h2 : Real.log R' ≤ 3 * y n := by
    unfold R'
    rcases max_choice Λ (Real.exp (y n)) with h|h
    · rw [h]; exact hlog
    · rw [h,Real.log_exp]; linarith
  obtain ⟨hs,hH',hsize,hrest⟩ := ht (m n) R' hlo hhi hr' h1 h2 hc
  have hmn : n₀ ≤ m n := Nat.ceil_le.mpr hlo
  have hnm : m n ≤ 2 * n₀ := by
    have hlow : M₀ ≤ (n₀ : ℝ) := Nat.le_ceil _
    have hi : (m n : ℝ) ≤ 2 * (n₀ : ℝ) := by linarith
    exact_mod_cast hi
  refine ⟨hs,hp.2.1,hlog,?_,hH',(pow_le_pow_left₀ hh.le (le_max_left _ _) _).trans hsize,hrest⟩
  intro _ haux hdv σ g t
  exact hsec (m n) hmn hnm n (by simpa using hH') (F n) hs hc
    (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P n) haux hdv (L n ≃ₐ[K] L n)
    (B n) (hB n) σ g t

end Q484.Quant


