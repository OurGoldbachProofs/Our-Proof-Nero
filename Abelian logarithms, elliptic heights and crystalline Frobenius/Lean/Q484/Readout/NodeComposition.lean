import Q484.Local.DiscExpansion
import Q484.Arch.TracePolynomial
import Q484.Readout.GeometricJet

namespace Q484.Readout
open Filter MvPolynomial Q484.Local
open scoped Topology
noncomputable section

variable {l n : ℕ}

private theorem nodeCoeffBound {σ : Type} (p : Fin l → MvPolynomial σ ℂ)
    {B : ℝ} (hb : 0 ≤ B) (hp : ∀ i, (∑ e ∈ (p i).support, ‖(p i).coeff e‖) ≤ B)
    (k : Fin l → ℕ) (d : σ →₀ ℕ) :
    ‖(∏ i, p i ^ k i).coeff d‖ ≤ B ^ (∑ i, k i) := by
  classical
  have aux (i : Fin l) (q : MvPolynomial σ ℂ) (a : ℕ)
      (hq : ∀ e, ‖q.coeff e‖ ≤ B ^ a) (m : ℕ) (e : σ →₀ ℕ) :
      ‖(p i ^ m * q).coeff e‖ ≤ B ^ (m+a) := by
    induction m generalizing e with
    | zero => simpa using hq e
    | succ m ih =>
      rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
      exact (Arch.fixedPolynomial_coeff_mul _ _ (pow_nonneg hb _) ih e).trans
        (mul_le_mul_of_nonneg_right (hp i) (pow_nonneg hb _))
  suffices ∀ s : Finset (Fin l), ∀ e, ‖(∏ i ∈ s, p i ^ k i).coeff e‖ ≤
      B ^ (∑ i ∈ s, k i) from this _ d
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro e
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    intro e
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux i _ _ ih _ e

private theorem nodePolynomialSum (q : MvPolynomial (Fin l ⊕ Fin n) ℂ)
    (ξ : Fin l → ℂ) (w : Fin n → ℂ) :
    HasSum (fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
      q.coeff (discIndex p.1 p.2) * (∏ i, ξ i ^ p.1 i) * ∏ i, w i ^ p.2 i)
      (eval (Sum.elim ξ w) q) := by
  classical
  let e : ((Fin l → ℕ) × (Fin n → ℕ)) ≃ ((Fin l ⊕ Fin n) →₀ ℕ) :=
    { toFun := fun p => discIndex p.1 p.2
      invFun := fun d => (fun i => d (.inl i), fun i => d (.inr i))
      left_inv := by intro p; ext <;> simp
      right_inv := by intro d; ext i; cases i <;> simp }
  have ht : HasSum (fun d : (Fin l ⊕ Fin n) →₀ ℕ =>
      q.coeff d * d.prod (fun i m => Sum.elim ξ w i ^ m)) (eval (Sum.elim ξ w) q) := by
    have he : eval (Sum.elim ξ w) q = ∑ d ∈ q.support,
        q.coeff d * d.prod (fun i m => Sum.elim ξ w i ^ m) := by
      conv_lhs => rw [MvPolynomial.as_sum q]
      simp only [map_sum, eval_monomial]
    rw [he]
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    rw [show q.coeff d = 0 from not_ne_iff.mp (mt mem_support_iff.mpr hd), zero_mul]
  refine (e.hasSum_iff.mpr ht).congr_fun ?_
  rintro ⟨j,a⟩
  change _ = q.coeff (discIndex j a) * (discIndex j a).prod _
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp [mul_assoc]

private theorem nodeProductBound {r : ℝ} (z : Fin l → ℂ) (hz : ‖z‖ ≤ r)
    (j : Fin l → ℕ) : ‖∏ i, z i ^ j i‖ ≤ r ^ (∑ i, j i) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _

variable (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : ℂ) (v : Fin n → ℂ)
    (P : (Fin l → ℕ) → ℂ)

private theorem nodeSummable {B t : ℝ} (hb : 0 ≤ B)
    (hp : ∀ i, (∑ e ∈ (discAtIdentity h x v i).support,
        ‖(discAtIdentity h x v i).coeff e‖) ≤ B)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : Summable (fun k => ‖P k‖ * (B*t) ^ (∑ i, k i)))
    (ξ : Fin l → ℂ) (w : Fin n → ℂ) (hξ : ‖ξ‖ ≤ t*(1/2)) (hw : ‖w‖ ≤ t*(1/2)) :
    Summable (fun p : (Fin l → ℕ) × ((Fin l → ℕ) × (Fin n → ℕ)) =>
      P p.1 * (∏ i, discAtIdentity h x v i ^ p.1 i).coeff (discIndex p.2.1 p.2.2) *
        (∏ i, ξ i ^ p.2.1 i) * ∏ i, w i ^ p.2.2 i) := by
  have geo (m : ℕ) := geometricJet_summable m (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)
  have hg := summable_mul_of_summable_norm (geo l).norm (geo n).norm
  apply Summable.of_norm_bounded (summable_mul_of_summable_norm hs.norm hg.norm)
  rintro ⟨k,j,a⟩
  change ‖P k * (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a) *
      (∏ i, ξ i ^ j i) * ∏ i, w i ^ a i‖ ≤
    ‖P k‖ * (B*t) ^ (∑ i, k i) * ((1/2 : ℝ) ^ (∑ i, j i) * (1/2 : ℝ) ^ (∑ i, a i))
  by_cases hk : (∑ i, j i) + (∑ i, a i) < ∑ i, k i
  · rw [discOrder h x v k j a hk, mul_zero, zero_mul, zero_mul, norm_zero]
    positivity
  rw [norm_mul, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (nodeCoeffBound _ hb hp k (discIndex j a)) (norm_nonneg _))
    (nodeProductBound ξ hξ j) (norm_nonneg _) (by positivity))
    (nodeProductBound w hw a) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc (‖P k‖ * _), ← pow_add, mul_pow t, mul_pow B, ← pow_add]
  have hle := pow_le_pow_of_le_one ht.le ht1 (le_of_not_gt hk)
  calc
    _ ≤ ‖P k‖ * B ^ (∑ i, k i) *
        (t ^ (∑ i, k i) * (1 / 2 : ℝ) ^ ((∑ i, j i) + ∑ i, a i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    _ = _ := by ring

theorem nodeComposition (f : (Fin l → ℂ) → ℂ)
    (hs : ∀ᶠ z in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun k => P k * ∏ i, z i ^ k i) (f z)) :
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun p : (Fin l → ℕ) × (Fin n → ℕ) =>
        discExpansion h x v P p.1 p.2 * (∏ i, ξ i ^ p.1 i) * ∏ u, w u ^ p.2 u)
        (f (fun i => eval (Sum.elim ξ w) (discAtIdentity h x v i))) := by
  classical
  let mass := fun i => ∑ e ∈ (discAtIdentity h x v i).support,
    ‖(discAtIdentity h x v i).coeff e‖
  let B := ∑ i, mass i
  have hb : 0 ≤ B := by unfold B mass; positivity
  have hp (i : Fin l) : mass i ≤ B :=
    Finset.single_le_sum (f := mass) (fun _ _ => by unfold mass; positivity)
      (Finset.mem_univ i)
  have hc : Tendsto (fun t : ℝ => fun _ : Fin l => ((B*t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => fun _ : Fin l => ((B*t : ℝ) : ℂ)) := by fun_prop
    simpa only [mul_zero, Complex.ofReal_zero, Pi.zero_def] using
      (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, hst, ht, ht1⟩ := ((hc.eventually hs).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
  change 0 < t at ht
  change t < 1 at ht1
  have hsB : Summable (fun k => ‖P k‖ * (B*t) ^ (∑ i, k i)) := by
    simpa only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb, abs_of_nonneg ht.le, Finset.prod_pow_eq_pow_sum] using hst.summable.norm
  let F := fun (ξ : Fin l → ℂ) (w : Fin n → ℂ) (i : Fin l) =>
    eval (Sum.elim ξ w) (discAtIdentity h x v i)
  have c₁ : Continuous (fun ξ => F ξ 0) := by
    apply continuous_pi
    intro i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with _ | ⟨_ | c,r⟩ <;> simp [F, discAtIdentity] <;> fun_prop
  have h₀ : F 0 0 = 0 := by
    funext i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with _ | ⟨_ | c,r⟩ <;> simp [F, discAtIdentity]
  have hnear : Tendsto (fun ξ => F ξ 0) (𝓝 0) (𝓝 0) := by
    simpa only [h₀] using c₁.tendsto 0
  have small (m : ℕ) : ∀ᶠ z in 𝓝 (0 : Fin m → ℂ), ‖z‖ < t*(1/2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin m → ℂ) (by positivity : 0 < t*(1/2))] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [small l, hnear.eventually (Metric.ball_mem_nhds _ hε)] with ξ hξ hF
  have c₂ : Continuous (F ξ) := by
    apply continuous_pi
    intro i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with _ | ⟨_ | c,r⟩ <;> simp [F, discAtIdentity] <;> fun_prop
  filter_upwards [small n, (c₂.tendsto 0).eventually
    (Metric.isOpen_ball.mem_nhds hF)] with w hw hz
  let g := fun p : (Fin l → ℕ) × ((Fin l → ℕ) × (Fin n → ℕ)) =>
      P p.1 * (∏ i, discAtIdentity h x v i ^ p.1 i).coeff (discIndex p.2.1 p.2.2) *
        (∏ i, ξ i ^ p.2.1 i) * ∏ i, w i ^ p.2.2 i
  obtain ⟨s,hsum⟩ : Summable g := nodeSummable h x v P hb hp ht ht1.le hsB ξ w hξ.le hw.le
  have rows (k : Fin l → ℕ) : HasSum (fun p => g (k,p))
      (P k * ∏ i, F ξ w i ^ k i) := by
    simpa only [g, F, map_prod, map_pow, mul_assoc] using
      (nodePolynomialSum (∏ i, discAtIdentity h x v i ^ k i) ξ w).mul_left (P k)
  have heq : s = f (F ξ w) := (hsum.prod_fiberwise rows).unique (he hz)
  subst s
  have swap : HasSum (fun p : ((Fin l → ℕ) × (Fin n → ℕ)) × (Fin l → ℕ) =>
      g (p.2,p.1)) (f (F ξ w)) := (Equiv.prodComm _ _).hasSum_iff.mpr hsum
  apply swap.prod_fiberwise
  rintro ⟨j,a⟩
  rw [discExpansion, Finset.sum_mul, Finset.sum_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [mem_discIndices] at hk
  simp only [g, discOrder h x v k j a (lt_of_not_ge hk), mul_zero, zero_mul]

end
end Q484.Readout
