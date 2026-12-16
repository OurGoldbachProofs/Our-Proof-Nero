import Q484.Quant.MixedGridResult
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Mixed
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] {T : Type} [Fintype T]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq T] [Nonempty I]

open Q484.Division
open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : I → M}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem QuantitativeInput.mixed_labelled_generic [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] (x : QuantitativeInput d u E₀ z)
    (small : x.SmallValue)
    (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (expM : (I → ℂ) →+ fieldRows E.total ℂ × Additive (T → ℂˣ)) (expDegree : ℕ)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R.1).toMul))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K)^z i) = 1 → z = 0)
    {c : ℕ} (cd : SchemeRemond E T R c Ω) (hc : 0 < c)
    (p : ℕ) (hp : p.Prime) (hu₀ : 0 < u) (hu₁ : u = stoppingDimension (Fintype.card I) d)
    (b D : ℕ) (hf₀ : Fintype.card (Fin (Fintype.card I * d) → Letter I) ≤ b) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < d)
    {A₀ : ℝ} (hA : 1 ≤ A₀)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix I I ℂ) (hu : IsUnit U.det) (v : I → ℂ)
    (supply : ∀ N : ℕ → ℕ, (∀ᶠ r in atTop, 0 < N r) →
    let e := expDegree
    ∃ Z : Finset ℕ, (∀ q ∈ Z, Nat.Prime q) ∧
    ∃ L : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (L r)) (_fin : ∀ r, FiniteDimensional K (L r))
      (_norm : ∀ r, Normal K (L r)) (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
    ∃ Q : ∀ r, vectorPoints E T (L r),
    ∃ label : ∀ r, (I → ZMod (N r)) →+ vectorPoints E T (L r),
    (∀ᶠ r in atTop,
        Module.finrank K (L r) ≤ N r ^ e ∧ unramifiedOutside K (L r) (Z ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          divisionBoundConstant K Z * (N r : ℝ) ^ (e + 1) ∧
        vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorTower E T (L r) Ω (Q r)) = expM ((N r : ℂ)⁻¹ • v) ∧
        (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorTower E T (L r) Ω (label r w)) =
          periodValue expM (N r) w) ∧
        N r • Q r = vectorMarked E T R ∧
        Function.Injective (label r) ∧
        ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ w, label r w = t)) :
    x.MixedGenericResult (Ω := Ω) E R expM expDegree p b D A₀ τ U v := by
  unfold QuantitativeInput.MixedGenericResult
  obtain ⟨C,hC,hscale,j,q,hstage,hgrid⟩ := x.mixed_fixed_node_selected_grid (T := T) E R hdense hind cd hc
    p hp hu₀ hu₁ b D hf₀ hb hd hr hA hτ U hu v
  refine ⟨C,hC,hscale,j,q,?_⟩
  intro k y Y F P m N
  refine ⟨hstage,?_⟩
  intro e
  have hN : ∀ᶠ r in atTop, 0 < N r := by
    filter_upwards [hstage] with r h
    exact h.2.2.1.2.2.2.2.2.1
  obtain ⟨Z,hZ,L,nfL,finL,normL,enumL,Q,label,data⟩ :=
    supply N hN
  letI : ∀ r, FiniteDimensional K (L r) := finL
  letI : ∀ r, Normal K (L r) := normL
  letI enum : ∀ r, Fintype (L r ≃ₐ[K] L r) := enumL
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
  have hk : 1 ≤ ((Fintype.card I * d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card I * d from Nat.mul_pos Fintype.card_pos hr)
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
