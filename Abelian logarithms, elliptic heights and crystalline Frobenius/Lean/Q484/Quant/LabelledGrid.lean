import Q484.Quant.FixedNode
import Q484.Quant.LayerParameters
import Q484.Quant.SmallLevel
import Q484.Quant.DivisionCost
import Q484.Quant.MovingPaper
import Q484.Quant.PaperPrecision
import Q484.Quant.LabelledSequence
import Q484.Quant.Selected
import Q484.Quant.UniformJoint
import Q484.Quant.MovingStage
import Q484.Quant.NodeWindow
import Q484.Stopping.SamplingModulus
import Q484.Quant.WindowProduct
import Q484.Quant.SectionBudget
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

open Q484.Division
open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : Idx → M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem QuantitativeInput.labelled_grid [IsGalois K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] (x : QuantitativeInput d u E₀ z)
    (small : x.SmallValue)
    (E : VectorExtension A) (R : E.points)
    (milne : A.MilneFiniteFlat) (S₀ : Finset ℕ) (hS : ∀ q ∈ S₀, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R) S₀)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (Idx → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (p : ℕ) (hp : p.Prime) (hu₀ : 0 < u) (hu₁ : u = stoppingDimension (Fintype.card Idx) d)
    (b D : ℕ) (hf₀ : Fintype.card (Fin (Fintype.card Idx * d) → Letter Idx) ≤ b) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < d)
    {A₀ : ℝ} (hA : 1 ≤ A₀)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix Idx Idx ℂ) (hu : IsUnit U.det) (v : Idx → ℂ)
    (hv : expE v = restrictPoints E.total (fieldPointArrow K ℂ) R) :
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
    let e := Fintype.card Idx ^ 2 + Fintype.card Idx + 1
    ∃ Z : Finset ℕ, (∀ q ∈ Z, Nat.Prime q) ∧
    ∃ L : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (L r)) (_fin : ∀ r, FiniteDimensional K (L r))
      (_norm : ∀ r, Normal K (L r)) (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
    letI : ∀ r, FiniteDimensional K (L r) := _fin
    letI : ∀ r, Normal K (L r) := _norm
    letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := _enum
    ∃ Q : ∀ r, fieldRows E.total (L r),
    ∃ label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
    (∀ᶠ r in atTop,
        Module.finrank K (L r) ≤ N r ^ e ∧ unramifiedOutside K (L r) (Z ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          divisionBoundConstant K Z * (N r : ℝ) ^ (e + 1) ∧
        towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (Q r)) = expE ((N r : ℂ)⁻¹ • v) ∧
        (∀ w, towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (label r w)) =
          periodValue expE (N r) w) ∧
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ w, label r w = t) ∧
    Tendsto m atTop atTop ∧
    (∀ᶠ n in atTop,
      Real.logb 2 (Module.finrank ℚ (L n) : ℝ) +
        Real.logb 2 |(NumberField.discr (L n) : ℝ)| / (Module.finrank ℚ (L n) : ℝ) ≤
      ((2 * (k * (e + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m n : ℝ)) ∧
    ∃ i w : ℕ, i < u ∧ w ≤ u-i ∧
    (∃ᶠ n in atTop, j n = i ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = w) ∧
    ∀ {a : ℝ}, 0 < a →
    let yi := fun n => x.powerStage A₀ n i
    ∃ β lam : ℝ, 0 < β ∧ β < 1 ∧ 0 < lam ∧ lam * β < a ∧
    (∀ w : ℕ, w ≤ u-i → a*((1+x.θ)*(k:ℝ))*w < lam) ∧
    Tendsto (fun n => Real.log (stageD β lam (yi n)) / yi n) atTop (𝓝 0) ∧
    Tendsto (fun n => (x.rowBits A₀ 4 n i : ℝ) / Real.log (stageD β lam (yi n)))
      atTop (𝓝 0) ∧
    (1 ≤ i → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
        Real.log (stageD β lam (yi n))) atTop (𝓝 0)) ∧
    PaperScale m (fun n => ⌈stageD β lam (y n)⌉₊) ∧
    (∀ᶠ n in atTop, 40 * precision ((1+x.θ/2)*a/2) (m n) ⌈stageD β lam (y n)⌉₊ ≤
      30 * ((m n : ℝ) * stageD β lam (y n) ^ ((1 + x.θ) * a))) ∧
    (∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
      (2 : ℝ) ^ (-40 * ((m n : ℝ) * stageD β lam (y n) ^ ((1 + x.θ) * a)))) ∧
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∃ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      ∀ᶠ n in atTop, (∀ [NeZero (N n)] (haux : q n ∣ N n) (hdv : ∀ l : ↥(P n), l.val ∣ N n)
        (hi : Function.Injective (label n))
        (ho : ∀ t : fieldRows E.total (L n), N n • t = 0 → ∃ u, label n u = t)
        (hf : ∀ g : L n ≃ₐ[K] L n, g • (N n • Q n) = N n • Q n)
        (z : ∀ l : ↥(P n), B n l →ₗ[ZMod l.val] W n l),
        letI : NumberField (L n) := towerNumberField K (L n)
        letI : IsGalois K (L n) := towerGalois K (L n)
        Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P n) haux hdv
          (F n) (B n) (hB n) (globalOrdered (label n) hi ho (Q n) hf k)
          (groupCount β (y n)) ⌈y n⌉₊ z ((⌈stageD β lam (y n)⌉₊ : ℝ) ^ (-a)))) →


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
          localPair 1 ((2:ℝ) ^ (-40 * precision ((a+x.θ*a/2)/2) (m n) ⌈stageD β lam (y n)⌉₊))
            (pureCoordinates _ (jetDirection Idx M) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection Idx ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ (m n)^D →
        ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) S (x.form n)
          (fun _ : Option (Idx → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet k τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^((m n)^4))⁻¹, ¬ TraceCongruences T := by
  obtain ⟨C,hC,hscale,j,q,hstage,hgrid⟩ := x.fixed_node_selected_grid E R hdense cd
    p hp hu₀ hu₁ b D hf₀ hb hd hr hA hτ U hu v
  refine ⟨C,hC,hscale,j,q,?_⟩
  intro k y Y F P m N
  refine ⟨hstage,?_⟩
  intro e
  have hN : ∀ᶠ r in atTop, 0 < N r := by
    filter_upwards [hstage] with r h
    exact h.2.2.1.2.2.2.2.2.1
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨Z,hZ,L,nfL,finL,normL,Q,label,data⟩ :=
    labelled_division_sequence Ω E R milne S₀ hS hgood hFW expE onto ker v hv N hN
  letI : ∀ r, FiniteDimensional K (L r) := finL
  letI : ∀ r, Normal K (L r) := normL
  letI enum : ∀ r, Fintype (L r ≃ₐ[K] L r) := fun r => Fintype.ofFinite _
  have hm : Tendsto m atTop atTop := power_index_tendsto hC
    (x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u-1 < u by omega))
    (j := j) (u := u) (hstage.mono fun _ h => ⟨h.1,h.2.2.2.1⟩)
  refine ⟨Z,hZ,L,nfL,finL,normL,enum,Q,label,data,hm,?_,?_⟩
  · filter_upwards [data,hm.eventually (eventually_ge_atTop 1),
      (tendsto_natCast_atTop_atTop.comp hm).eventually
        (eventually_ge_atTop (divisionBoundConstant K Z))] with n h hn hB
    exact division_binary_cost (L n) (k := k) (e := e + 1) hn hB h.2.2.1
  have hf : ∃ᶠ n in atTop, ∃ t : Fin u × Fin (u+1),
      j n = t.1.val ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = t.2.val := by
    apply Eventually.frequently
    filter_upwards [hstage] with n h
    exact ⟨(⟨j n,h.1⟩,⟨_,Nat.lt_succ_of_le (h.2.1.trans (Nat.sub_le _ _))⟩),rfl,rfl⟩
  obtain ⟨⟨i,w⟩,hi⟩ := Filter.frequently_exists.mp hf
  obtain ⟨n,hn,hst⟩ := (hi.and_eventually hstage).exists
  have hw := hst.2.1
  rw [hn.1,hn.2] at hw
  refine ⟨i.val,w.val,i.isLt,hw,hi,?_⟩
  intro a ha yi
  obtain ⟨β,lam,hβ,hβ',hl,hg,hcost,hlim,hrows,hcoeff⟩ := x.layer_parameters hr ha hA i.val i.isLt
  have hk : 1 ≤ ((Fintype.card Idx * d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card Idx * d from Nat.mul_pos Fintype.card_pos hr)
  have hpaper := x.moving_paper hk hA hb hscale hβ hβ' hl (j := j) (m := m)
    (hstage.mono fun _ h => ⟨h.1,h.2.2.2⟩)
  refine ⟨β,lam,hβ,hβ',hl,hg,hcost,hlim,hrows,hcoeff,hpaper,?_,?_,?_⟩
  · have hy : Tendsto y atTop atTop :=
      (x.moving_stage hk hA (show (0:ℝ) ≤ 4 by norm_num) j (hstage.mono fun _ h => h.1)).1
    exact (paper_precision_slack ((stageD_top hβ hl).comp hy) ha x.ht).2.mono fun n h => h (m n)
  · filter_upwards [hstage,small.powerLevel_bound hb hk ha hA hβ hβ' hl hscale] with n h hs
    exact hs (j n) h.1 (m n) h.2.2.2.1 h.2.2.2.2
  intro W
  choose B hB using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  refine ⟨B,hB,?_⟩
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : NeZero l.val := ⟨(primeWindow_mem l.property).2.2.ne_zero⟩
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  have hraw := hgrid ha hβ hβ' hl hg (fun r => ↥(L r)) Q label B hB
    (data.mono fun _ h => h.2.2.2.2.2)
  have hy : Tendsto y atTop atTop :=
    (x.moving_stage hk hA (show (0:ℝ) ≤ 4 by norm_num) j (hstage.mono fun _ h => h.1)).1
  filter_upwards [hraw,(paper_precision_slack ((stageD_top hβ hl).comp hy) ha x.ht).2]
    with n hn hprec
  intro models
  obtain ⟨hs,hshear,hlo,hup,hfreq,hcoeff',hΛ,hrank,hjet,htrace⟩ := hn models
  refine ⟨hs,hshear,hlo,hup,hfreq,hcoeff',hΛ,hrank,?_,htrace⟩
  intro word
  refine ⟨(hjet word).1,(hjet word).2.1,(hjet word).2.2.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [show (a+x.θ*a/2)/2 = (1+x.θ/2)*a/2 by ring]
  rw [neg_mul, neg_mul]
  exact neg_le_neg (hprec (m n))

end Q484.Quant



