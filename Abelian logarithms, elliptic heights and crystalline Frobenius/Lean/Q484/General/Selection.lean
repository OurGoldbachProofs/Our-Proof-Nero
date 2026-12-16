import Q484.Main.SelectedSequence

namespace Q484.General
open Q484.Stopping Q484.Scales Q484.Readout Filter Module
open Q484.Main (stageSize stageError stageSize_ge stageSize_anti stage_budget integralSolutions
  integralSolutions_iff ConditionedAt choose_nat_eventually primeWindowSet primeWindow_mem)
open scoped Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sample_stage (x : κ → ℂ) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j R : ℕ) (δ : ℝ)
    (hR : 1 ≤ R) (hb : ∀ l < j, H l ≤ (R : ℤ))
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ) :
    let d := Fintype.card κ
    let h := x
    ∃ v ∈ equationSpace ℂ (stageForms G h H ε j),
      ‖h-v‖ ≤ (d : ℝ) * ((d.factorial : ℝ) * ((R:ℝ)+1)^d * δ) := by
  intro d h
  apply stage_distance _ _ _ _ _ _ _ _ _ hδ he
  · exact hz
  · intro g hg y
    rcases hg with hsym | ⟨l, hl, hnorm, _⟩
    · exact (hG g hsym y).trans hR
    · have hle := (hnorm y).trans (hb l hl)
      have hh : ((g y).natAbs : ℤ) ≤ (R : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hle
      exact_mod_cast hh

theorem choose_stage (e : κ) (x : κ → ℂ) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    (H : ℕ → ℤ) (ε δ : ℕ → ℝ) (R N : ℕ → ℕ)
    (d : ℕ) (hd : d = Fintype.card κ)
    (hR : ∀ j ≤ d, 1 ≤ R j) (hb : ∀ j ≤ d, ∀ l < j, H l ≤ (R j : ℤ))
    (hδ : ∀ j ≤ d, 0 ≤ δ j) (he : ∀ j ≤ d, ∀ l < j, ε l ≤ δ j)
    (budget : ∀ j ≤ d, (d:ℝ) * ((d.factorial:ℝ) * ((R j:ℝ)+1)^d * δ j) ≤
      ((2:ℝ)^((N j)^5))⁻¹)
    (terminal : ((2:ℝ)^((N d)^5))⁻¹ < ‖x e‖) :
    let h := x
    let F := stageForms G h H ε
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹ ∧
      ∀ f : κ → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < ε j → ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  intro h F
  have near (j : ℕ) (hj : j ≤ d) :
      ∃ v ∈ equationSpace ℂ (F j), ‖h-v‖ ≤ ((2:ℝ)^((N j)^5))⁻¹ := by
    obtain ⟨v,hv,he'⟩ := sample_stage x G hG hz H ε j (R j) (δ j)
      (hR j hj) (hb j hj) (hδ j hj) (he j hj)
    refine ⟨v,hv,le_trans ?_ (budget j hj)⟩
    simpa only [hd] using he'
  obtain ⟨v,hv,herr⟩ := near d le_rfl
  obtain ⟨j,hj,hc,hq,hf⟩ := stopped_equations G h H ε d
    hd.ge ⟨v,hv,herr.trans_lt (terminal.trans_le (norm_le_pi_norm x e))⟩
  obtain ⟨y,hy,hy'⟩ := near j hj.le
  refine ⟨j,hj,hc,hq,?_,hf⟩
  exact (Metric.infDist_le_dist_of_mem hy).trans (by rwa [dist_eq_norm])

theorem eventual_stage (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    (d : ℕ) (hd : d = Fintype.card κ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ → ℤ, (∀ i < d, H i ≤ (2:ℤ)^n) →
    let h := x
    let F := stageForms G h H (stageError d n)
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤
        ((2:ℝ)^((stageSize d n j)^5))⁻¹ ∧
      ∀ f : κ → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < stageError d n j →
        ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4, eventually_ge_atTop d,
    eventually_ge_atTop (d*d.factorial)] with n hn hn4 hnd hnf
  intro H hH
  have hn1 : 1 ≤ n := by omega
  have hge := fun j => stageSize_ge d n j hn1
  refine choose_stage e x G hG hz H (stageError d n)
    (fun j => ((2:ℝ)^((stageSize d n j)^10))⁻¹)
    (fun _ => 2^n) (stageSize d n) d hd (fun _ _ => one_le_pow₀ (by decide))
    ?_ (fun _ _ => by positivity) ?_ ?_ ?_
  · intro j hj i hi
    simpa using hH i (hi.trans_le hj)
  · intro j _ i hi
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hi)) _
  · intro j _
    have hR := Nat.pow_le_pow_right (n := 2) (by decide) (hge j)
    exact stage_budget _ _ _ (hnd.trans (hge j)) (hn4.trans (hge j))
      ((hnf.trans (Nat.lt_two_pow_self (n := n)).le).trans hR) hR
  · refine lt_of_le_of_lt ?_ hN
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact (hn.trans (hge d)).trans (by
      simpa using Nat.pow_le_pow_right (hn1.trans (hge d)) (show 1 ≤ 5 by decide))

noncomputable def stageSystem (x : κ → ℂ) (G : Set (κ → ℤ))
    (d : ℕ) (size : ℕ → ℕ) (H : ℕ → ℕ → ℤ) (n j : ℕ) : Set (κ → ℤ) :=
  stageForms G x (H n) (stageError d (size n)) j

/-- There is one choice of the stopping index for each sufficiently large
input size. All conclusions hold on this same sequence, including the
rational and complex equalities and the integral separation test. -/
theorem stage_choice (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    (d : ℕ) (hd : d = Fintype.card κ) (H : ℕ → ℕ → ℤ)
    (size : ℕ → ℕ) (hs : Tendsto size atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ i < d, H n i ≤ (2:ℤ)^(size n)) :
    let F := stageSystem x G d size H
    ∃ j : ℕ → ℕ, Tendsto (fun n => stageSize d (size n) (j n)) atTop atTop ∧
      ∀ᶠ n in atTop, j n < d ∧
        equationSpace ℂ (F n (j n+1)) = equationSpace ℂ (F n (j n)) ∧
        equationSpace ℚ (F n (j n+1)) = equationSpace ℚ (F n (j n)) ∧
        Metric.infDist x (equationSpace ℂ (F n (j n)) : Set _) ≤
          ((2:ℝ)^((stageSize d (size n) (j n))^5))⁻¹ ∧
        ∀ f : κ → ℤ, (∀ y, |f y| ≤ H n (j n)) →
          ‖integralForm ℂ f x‖ < stageError d (size n) (j n) →
          ∀ v ∈ equationSpace ℂ (F n (j n)), integralForm ℂ f v = 0 := by
  intro F
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hs.eventually (eventual_stage e x hx G hG hz d hd)).and hb)
  have useStage (n : ℕ) := (ha (max a n) (le_max_left ..)).1 (H (max a n))
    (ha (max a n) (le_max_left ..)).2
  choose j hj using useStage
  refine ⟨j, tendsto_atTop.2 ?_, ?_⟩
  · intro m
    filter_upwards [hs.eventually (eventually_ge_atTop m),
      hs.eventually (eventually_ge_atTop 1)] with n hn hn1
    exact hn.trans (stageSize_ge d (size n) _ hn1)
  · filter_upwards [eventually_ge_atTop a] with n hn
    have h := hj n
    rw [max_eq_right hn] at h
    exact h

theorem choose_levels (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    (d : ℕ) (hd : d = Fintype.card κ) {b : ℕ} (hb : 0 < b) :
    let F := stageSystem x G d (level b d) (cutoff b)
    ∃ j : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, j r < d ∧
        equationSpace ℂ (F r (j r+1)) = equationSpace ℂ (F r (j r)) ∧
        equationSpace ℚ (F r (j r+1)) = equationSpace ℚ (F r (j r)) ∧
        Metric.infDist x (equationSpace ℂ (F r (j r)) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d r) (j r))^5))⁻¹ ∧
        ∀ f : κ → ℤ, (∀ y, |f y| ≤ cutoff b r (j r)) →
          ‖integralForm ℂ f x‖ < stageError d (level b d r) (j r) →
          ∀ z ∈ equationSpace ℂ (F r (j r)), integralForm ℂ f z = 0 := by
  intro F
  have hcut : ∀ᶠ r in atTop, ∀ i < d, cutoff b r i ≤ (2:ℤ)^level b d r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact fun _ hi => cutoff_le hb hr hi.le
  obtain ⟨j, hm, h⟩ := stage_choice e x hx G hG hz d hd (cutoff b) (level b d) (level_top b d) hcut
  exact ⟨j, hm, degree_top_stages hb (d := d) (j := j) (h.mono fun _ hh => hh.1), h⟩

theorem stage_rows (x : κ → ℂ) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (d : ℕ) (hd : d = Fintype.card κ) (size : ℕ → ℕ)
    (H : ℕ → ℕ → ℤ) (n j R : ℕ) (hr : 1 ≤ R) (hb : ∀ l < j, H n l ≤ (R : ℤ)) :
    let F := stageSystem x G d size H n j
    ∀ f ∈ F, ∀ y, (f y).natAbs ≤ R := by
  intro F f hf y
  rcases hf with hs | ⟨l,hl,hf,_⟩
  · exact (hG f hs y).trans hr
  · have hh : ((f y).natAbs : ℤ) ≤ (R : ℤ) := by
      rw [Int.natCast_natAbs]
      exact (hf y).trans (hb l hl)
    exact_mod_cast hh

theorem stage_lattice (x : κ → ℂ) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (d : ℕ) (hd : d = Fintype.card κ) (size : ℕ → ℕ)
    (H : ℕ → ℕ → ℤ) (n j R : ℕ) (hr : 1 ≤ R) (hb : ∀ l < j, H n l ≤ (R : ℤ)) :
    let F := stageSystem x G d size H n j
    ∃ r m : ℕ, r + m = d ∧ ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
      (∀ i y, |(B i : κ → ℤ) y| ≤ (r.factorial : ℤ) * (R : ℤ)^r * m) ∧
      equationSpace ℚ F = Submodule.span ℚ
        (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ)) := by
  intro F
  have hR := stage_rows x G hG d hd size H n j R hr hb
  obtain ⟨r,m,hm,B,hB⟩ := saturatedBasis F _ R (integralSolutions_iff F) hR
  exact ⟨r,m,hm.trans hd.symm,B,hB,saturatedSpan F _ (integralSolutions_iff F) B⟩

theorem positive_rank (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    {b d : ℕ} (hd : d = Fintype.card κ) (hb : 0 < b)
    (j : ℕ → ℕ) (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop) :
    let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
    (∀ᶠ r in atTop, Metric.infDist x (equationSpace ℂ (F r) : Set _) ≤
      ((2:ℝ)^((stageSize d (level b d r) (j r))^5))⁻¹) →
    ∀ᶠ r in atTop, 0 < finrank ℤ (integralSolutions (F r)) ∧
      finrank ℤ (integralSolutions (F r)) ≤ d ∧
      ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions (F r)),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
        equationSpace ℚ (F r) = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ)) := by
  intro F hclose
  have hpos : 0 < ‖x e‖ := norm_pos_iff.mpr hx
  obtain ⟨N,hsmall⟩ := exists_pow_lt_of_lt_one hpos (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hsmall
  filter_upwards [hclose, hN.eventually (eventually_ge_atTop N),
    eventually_ge_atTop (d.factorial*d+d+1)] with r hc hn hr
  have hr1 : 1 ≤ r := by omega
  obtain ⟨u,m,hum,B,hB,hspan⟩ := stage_lattice x G hG d hd (level b d)
    (cutoff b) r (j r) (2^prevBits b r (j r)) (by change 0 < 2^prevBits b r (j r); positivity)
      (fun _ hi => previous_cutoff hb hr1 hi)
  have heq : finrank ℤ (integralSolutions (F r)) = m := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rw [heq]
  refine ⟨?_, by omega, m, B, ?_, hspan⟩
  · by_contra! hm
    have hbot : equationSpace ℚ (F r) = ⊥ := by
      apply bot_unique
      rw [show equationSpace ℚ (F r) = _ from hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact False.elim (by have := i.isLt; omega)
    have hcomplex : equationSpace ℂ (F r) = ⊥ := by
      rw [equationSpace_complexify, hbot]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      have hzero : z = 0 := by simpa using hz
      simp [hzero]
      rfl
    have hpow : N ≤ stageSize d (level b d r) (j r)^5 :=
      hn.trans (Nat.le_self_pow (by decide) _)
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^N)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hpow)
    simp only [one_div] at hinv
    have hnear := hc.trans_lt ((hinv.trans_lt hsmall).trans_le (norm_le_pi_norm x e))
    obtain ⟨z,hz,hz'⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ (F r)).zero_mem⟩).mp hnear
    rw [hcomplex] at hz
    have hzero : z = 0 := by simpa using hz
    rw [hzero,dist_zero_right] at hz'
    exact (lt_irrefl _) hz'
  · intro i y
    apply (hB i y).trans
    exact_mod_cast height_bound (j := j r) hb hr hum

structure SelectedAt (e : κ) (x : κ → ℂ) (G : Set (κ → ℤ)) (k : ℕ)
    (p b d r j q : ℕ) : Prop where
  stage : j < d
  close : Metric.infDist x
    (equationSpace ℂ (stageSystem x G d (level b d) (cutoff b) r j) : Set _) ≤
    ((2:ℝ)^((stageSize d (level b d r) j)^5))⁻¹
  basis : let F := stageSystem x G d (level b d) (cutoff b) r j
          0 < finrank ℤ (integralSolutions F) ∧ finrank ℤ (integralSolutions F) ≤ d ∧
          ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
            (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r j) ∧
            equationSpace ℚ F = Submodule.span ℚ
              (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ))
  sampling : ConditionedAt e x
    (stageSystem x G d (level b d) (cutoff b) r j)
    (primeWindowSet (window b r j)) p k (stageSize d (level b d r) j) q

  rows : ∀ f ∈ stageSystem x G d (level b d) (cutoff b) r j,
    ∀ i, (f i).natAbs ≤ 2^prevBits b r j

/-- The integer stage, prime pool and auxiliary prime are fixed before
any local complement or Galois element is chosen. -/
theorem selected_sequence (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    {k : ℕ} (hk : 0 < k) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card κ) (hb : 0 < b) :
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, SelectedAt e x G k p b d r (j r) (q r) := by
  obtain ⟨j,hN,hD,h⟩ := choose_levels e x hx G hG hz d hd hb
  have hj := h.mono fun _ hh => hh.1
  have hc := h.mono fun _ hh => hh.2.2.2.1
  have hw := positive_rank e x hx G hG hd hb j hN hc
  let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
  let P := fun r => primeWindowSet (window b r (j r))
  have hsampling := actual_sampling e x hx hb p k hp hk hj
    (show (0:ℝ) < 1 by norm_num) P (Eventually.of_forall fun r => by
      refine ⟨fun l hl => ⟨(primeWindow_mem hl).1.le,(primeWindow_mem hl).2.1⟩,
        fun l hl => (primeWindow_mem hl).2.2, ?_⟩
      rw [one_mul]
      exact le_rfl) F (hw.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
        (h.mono fun _ hh => hh.2.2.2.2)
  obtain ⟨q,hq⟩ := choose_nat_eventually hsampling
  refine ⟨j,q,hN,hD,?_⟩
  filter_upwards [hj,hc,hw,hq,eventually_ge_atTop 1] with r hr hcr hwr hqr hr1
  refine ⟨hr,hcr,hwr,hqr,?_⟩
  exact stage_rows x G hG d hd (level b d) (cutoff b) r (j r) (2^prevBits b r (j r))
    (by change 0 < 2^prevBits b r (j r); positivity) (fun _ hi => previous_cutoff hb hr1 hi)

end Q484.General
