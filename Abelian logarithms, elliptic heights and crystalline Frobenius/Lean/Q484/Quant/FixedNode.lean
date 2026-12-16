import Q484.Quant.NodeGrid

/-! The finite set of shear tests is chosen before imposing an orbit bound.
Thus each index can use its own certificate, and a fixed layer only needs
certificates along the indices that select it. -/
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.Quant
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {Idx₀ : Type} [Fintype Idx₀] [DecidableEq Idx₀]

set_option maxHeartbeats 1400000 in
theorem pointwise_window_stable (k : ℕ) (F : ℕ → Set (TensorWord Idx₀ k → ℤ))
    (y : ℕ → ℝ) (bits : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (𝓝 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β L a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) (hg : L * β < a) (V : ℝ)
    {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] :
    let P := fun i => primeWindowSet ⌊y i⌋₊
    let W := fun i (l : ↥(P i)) => reducedEquationLattice l.val (F i)
    ∀ (B : ∀ i, ∀ l : ↥(P i), Submodule (ZMod l.val) (TensorWord Idx₀ k → ZMod l.val))
      [∀ i, ∀ l : ↥(P i), Fintype (B i l →ₗ[ZMod l.val] W i l)]
      (h : ∀ i, ∀ l : ↥(P i), IsCompl (W i l) (B i l))
      (ρ : ∀ i, ∀ l : ↥(P i), G i →* ((TensorWord Idx₀ k → ZMod l.val) ≃ₗ[ZMod l.val]
        (TensorWord Idx₀ k → ZMod l.val))),
      (∀ w : Idx₀ → ℤ, ∀ᶠ i in atTop, ∀ l : ↥(P i), ∃ g : G i,
        ∀ z : TensorWord Idx₀ k → ZMod l.val,
          ρ i l g z = ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      ∀ᶠ i in atTop, (∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (groupCount β (y i)) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * stageD β L (y i) ^ (-a)) →
      ∀ x : Idx₀ → ℂ, ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k x v ∈ equationSpace ℂ (F i) := by
  intro P W B _ h ρ hρ
  obtain ⟨tests, htst⟩ := shear_tests Idx₀ k
  have he : ∀ᶠ i in atTop, ∀ w ∈ tests,
      (∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (groupCount β (y i)) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * stageD β L (y i) ^ (-a)) →
      ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k (fun j => (w j : ℂ)) v ∈ equationSpace ℂ (F i) := by
    apply (eventually_all_finset tests).mpr
    intro w _
    obtain ⟨M,hM⟩ := intTensorShear_bound k w
    filter_upwards [hy.eventually (window_prime_invariance hb hb' hl hg V),
      minor_size (Fintype.card (TensorWord Idx₀ k)) M y bits hy hbits,
      hrows, hρ w] with i ht hd hr hact
    intro hu
    obtain ⟨d,hsize,hminor⟩ := hd
    refine ht (F i) (intTensorShear k w)
      (tensorShear k (fun j => (w j : ℂ))).toLinearMap (intTensorShear_action k w)
      (2 ^ bits i) M d hr hM hminor hsize (B i) (h i) (ρ i) ?_ hu
    intro l
    obtain ⟨g,hg⟩ := hact l
    exact ⟨g,1,fun v => by rw [one_smul, hg]⟩
  exact he.mono fun i hi hu => htst _ (fun w hw => hi w hw hu)

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem fixed_node_galois_stability (E : VectorExtension A) (R : E.points)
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
      ∀ᶠ r in atTop, (∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        letI : NumberField (L r) := towerNumberField K (L r)
        letI : IsGalois K (L r) := towerGalois K (L r)
        Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
          (groupCount β (y r)) ⌈y r⌉₊ z ((⌈stageD β lam (y r)⌉₊ : ℝ) ^ (-a)))) →
      ∀ x : Idx → ℂ, ∀ v ∈ equationSpace ℂ (F r),
        tensorShear k x v ∈ equationSpace ℂ (F r) := by
  intro P W hdiv hq label B _ hB data
  have hyt : Tendsto (fun i => ⌊y i⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hy
  obtain ⟨ρ, hreal, hρ⟩ := cd_eventual_window E R hdense cd Idx k N
    (fun i => ⌊y i⌋₊) hyt hdiv L Q label data
  have hst := pointwise_window_stable k F y bits hy hbits hrows hb hb' hl hg (Module.finrank ℚ K)
    (G := fun r => L r ≃ₐ[K] L r) B hB ρ hρ
  filter_upwards [hdiv,hq,data,hst,hreal,hy.eventually real_prime_window,
    hy.eventually (eventually_gt_atTop 0),
    hy.eventually (stage_fraction hb hl (show (0:ℝ) < 1 by norm_num) hg 1)]
    with r hr hq' hh hs he hp hy0 hc
  intro hm
  apply hs
  let _ : NeZero (N r) := ⟨hr.1.ne'⟩
  let _ : NumberField (L r) := towerNumberField K (L r)
  let _ : IsGalois K (L r) := towerGalois K (L r)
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

open Q484.Criterion Q484.Tensor MvPolynomial

variable [Nonempty Idx]

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : Idx → M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem QuantitativeInput.fixed_node_selected_grid (x : QuantitativeInput d u E₀ z)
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
  intro a β lam ha hβ hβ' hl hg L _ _ _ _ _ _ _ Q W label B _ hB data
  obtain ⟨C',_,hScale',hgrid⟩ := x.uniform_joint_grid b D hb hd hr ha hA hβ hβ' hl hτ U hu v
  have hsame : C' = C := hScale'.1
  subst C'
  have hk := Nat.mul_pos (Fintype.card_pos (α := Idx)) hr
  have hj' := hj.mono fun _ h => h.1
  obtain ⟨hy,hbits⟩ := x.moving_stage (by exact_mod_cast hk) hA (show (0:ℝ) ≤ 4 by norm_num) j hj'
  have hmod : ∀ᶠ r in atTop, (0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r) ∧ q r ∣ N r := by
    filter_upwards [hq] with r h
    obtain ⟨hn,hqn,hdv,_⟩ := sampling_modulus (P r) (q r)
      (Module.finrank ℤ (integralSolutions (F r))) k
      (fun _ hp => (primeWindow_mem hp).2.2) h.2.2.2.2.1.1 h.2.2.2.1 hk
    exact ⟨⟨hn,hdv⟩,hqn⟩
  have hstable := fixed_node_galois_stability E R hdense cd k F y
    (fun n => x.rowBits A₀ 4 n (j n)) N q hy hbits (hq.mono fun _ h => h.2.2.1)
    hβ hβ' hl hg L Q (hmod.mono fun _ h => h.1) (hmod.mono fun _ h => h.2)
    label B hB data
  have hn0 : Tendsto (fun n => naturalLevel C (x.powerStage A₀ n (u-1)) (j n)) atTop atTop := by
    have hpos : 0 < u := by obtain ⟨n,hn⟩ := hj'.exists; omega
    have ht := x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u - 1 < u by omega)
    apply tendsto_atTop.mpr
    intro a
    have hh : ∀ᶠ n in atTop, ∀ i ∈ Finset.range u,
        a ≤ naturalLevel C (x.powerStage A₀ n (u-1)) i :=
      (eventually_all_finset _).mpr fun i _ =>
        ((naturalLevel_tendsto hC i).comp ht).eventually (eventually_ge_atTop a)
    exact (hh.and hj').mono fun n h => h.1 _ (Finset.mem_range.mpr h.2)
  filter_upwards [hj',hq,hstable,hgrid,hy.eventually window_product,hy.eventually (eventually_ge_atTop 0),
    hn0.eventually (x.section_budget hτ U hu.ne_zero v 1)] with n hjn hn hstableᵢ ht hp hy0 hsec
  intro models
  have hs := hstableᵢ models
  let M₀ := powerLevel C (Y n) (j n)
  let n₀ := naturalLevel C (Y n) (j n)
  let S := equationSpace ℂ (F n)
  let Λ := ((∏ l ∈ P n, l : ℕ) : ℝ)
  have hlo : M₀ ≤ (m n : ℝ) := hn.2.2.2.2.2.1
  have hhi : (m n : ℝ) ≤ 2 * M₀ := hn.2.2.2.2.2.2
  have hc := hn.2.1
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
  obtain ⟨hH',hsize,hrest⟩ := ht (j n) (Finset.mem_range.mpr hjn) (m n) R' S hlo hhi hr' h1 h2 hs hc
  have hmn : n₀ ≤ m n := Nat.ceil_le.mpr hlo
  have hnm : m n ≤ 2 * n₀ := by
    have hlow : M₀ ≤ (n₀ : ℝ) := Nat.le_ceil _
    have hi : (m n : ℝ) ≤ 2 * (n₀ : ℝ) := by linarith
    exact_mod_cast hi
  refine ⟨hc,hs,hp.2.1,hlog,?_,hH',(pow_le_pow_left₀ hh.le (le_max_left _ _) _).trans hsize,hrest⟩
  intro _ haux hdv σ g t
  exact hsec (m n) hmn hnm n (by simpa using hH') (F n) hs hc
    (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P n) haux hdv (L n ≃ₐ[K] L n)
    (B n) (hB n) σ g t

end Q484.Quant






