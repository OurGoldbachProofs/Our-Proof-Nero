import Q484.Readout.RowOrbitLetter

namespace Q484.Readout

open Q484.Arch Q484.Smooth MvPolynomial

open scoped NumberField

private theorem gaussianDyadic_polynomialBound {σ F : Type*} [Field F] (ρ : F →+* ℂ) (i : F)
    (hi : ρ i = Complex.I) (bits : ℕ) (p : MvPolynomial σ ℂ) :
    ∃ q : MvPolynomial σ F, q.support ⊆ p.support ∧ q.totalDegree ≤ p.totalDegree ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * q.coeff e = (a : F) + (b : F) * i) ∧
      (∀ (τ : F →+* ℂ) e, ‖τ (q.coeff e)‖ ≤ ‖p.coeff e‖ + 2 / (2 : ℝ) ^ bits) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤
        (∑ e ∈ p.support, ‖p.coeff e‖) + p.support.card * (2 / (2 : ℝ) ^ bits)) ∧
      ∀ z : σ → ℂ, ‖eval z (MvPolynomial.map ρ q) - eval z p‖ ≤
        2 / (2 : ℝ) ^ bits * ∑ e ∈ p.support, ‖e.prod (fun j n => z j ^ n)‖ := by
  classical
  obtain ⟨d, a, b, hd, hnorm, herr⟩ :=
    gaussianDyadic_family ρ i hi bits (fun e => p.coeff e)
  let q : MvPolynomial σ F := ∑ e ∈ p.support, monomial e (d e)
  have hcoeff (e : σ →₀ ℕ) : q.coeff e = if e ∈ p.support then d e else 0 := by
    simp [q, MvPolynomial.coeff_monomial]
  have hs : q.support ⊆ p.support := by
    intro e he
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp he) ((hcoeff e).trans (ite_eq_right h))
  refine ⟨q, hs, ?_, ?_, ?_, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_le fun e he =>
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ n => n)) (hs he)
  · intro e
    rw [hcoeff]
    by_cases h : e ∈ p.support
    · rw [ite_eq_left h]
      exact ⟨a e, b e, (hd e).1⟩
    · exact ⟨0, 0, by simp [h]⟩
  · intro τ e
    rw [hcoeff]
    by_cases he : e ∈ p.support
    · rw [ite_eq_left he]
      exact hnorm τ e
    · rw [ite_eq_right he, map_zero, norm_zero]
      positivity
  · intro τ
    calc
      _ ≤ ∑ e ∈ p.support, ‖τ (q.coeff e)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ e ∈ p.support, (‖p.coeff e‖ + 2 / (2 : ℝ) ^ bits) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [hcoeff, ite_eq_left he]
        exact hnorm τ e
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  · intro z
    have hp : eval z p = ∑ e ∈ p.support, p.coeff e * e.prod (fun j n => z j ^ n) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum, MvPolynomial.eval_monomial]
    rw [hp]
    simp only [q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    exact herr p.support (fun e => e.prod (fun j n => z j ^ n))

private theorem chart_polynomialBound {σ F : Type*} [Fintype σ] [Field F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ (ψ : F →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ B * Real.exp R + 2 / (2 : ℝ) ^ bits) ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * q.coeff e = (a : F) + (b : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ (z : σ → ℂ) (f h u : ℂ) (η K : ℝ), (∀ j, ‖z j‖ ≤ W) →
        0 < η → 4 * η ≤ ‖h‖ → ‖u‖ ≤ K * (2 * η) ^ M →
        8 * ‖eval z Z‖ ≤ (M : ℝ) → eval z P = (f * h ^ M - u) / h ^ M →
        ‖eval z (MvPolynomial.map ρ q) - f * Complex.exp (eval z Z)‖ ≤
          2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval z Z‖ + 2 * ‖f‖) * (1 / 2 : ℝ) ^ M := by
  let p := P * expPolynomial Z M
  have hp : p.totalDegree ≤ D := (sectionPolynomial_totalDegree P Z M).trans hd
  obtain ⟨q, _, hq, hden, hcoeff, hmass, herr⟩ := gaussianDyadic_polynomialBound ρ i hi bits p
  refine ⟨q, hq.trans hp, ?_, hden, ?_, ?_⟩
  · intro ψ j
    exact (hcoeff ψ j).trans (add_le_add (sectionPolynomial_coeff_le P Z M j hP hZ) le_rfl)
  · intro τ
    have hcard : (p.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ Fintype.card σ := by
      exact_mod_cast Q484.Quant.supportCardBound p hp
    have hs : (∑ e ∈ p.support, ‖p.coeff e‖) ≤ p.support.card * (B * Real.exp R) := by
      refine (Finset.sum_le_sum (s := p.support) fun e _ =>
        sectionPolynomial_coeff_le P Z M e hP hZ).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (hmass τ).trans ((add_le_add hs le_rfl).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  intro z f h u η K hw hη hh hu hz he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval z p) _).trans (add_le_add ?_ ?_)
  · refine (herr z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (support_monomial_mass p z hW hw).trans ?_
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hp) le_rfl) _)
      (pow_le_pow_right₀ hW hp) (pow_nonneg (zero_le_one.trans hW) _) (by positivity)
  · unfold p
    rw [map_mul, eval_expPolynomial, he]
    exact character_error _ _ _ _ M hη hh hu hz

theorem chart_letterBound {σ F X Y : Type*} [Fintype σ] [Field F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → F) (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z))) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ (ψ : F →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ B * Real.exp R + 2 / (2 : ℝ) ^ bits) ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∃ L E : Matrix Y Y ℂ, (shiftedJet S e p (fun x => a x q)).map ρ =
        shiftedJet S e p b + L + E ∧ L.rank ≤ bad.card * S.card ∧
        (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by
  obtain ⟨q, hq, hcoeff, hden, hmass, herr⟩ :=
    chart_polynomialBound ρ i hi P Z M bits D hd hB hW hP hZ
  refine ⟨q, hq, hcoeff, hden, hmass, ?_⟩
  apply shiftedJet_decomposition S hj e p bad ρ (fun x => a x q) b
    (fun x v => eval (z x v) (MvPolynomial.map ρ q) - f x v * Complex.exp (eval (z x v) Z))
    hr hr' hε hp
  · intro x hx v hv
    simpa only [sub_mul] using (ha x hx q v hv).sub (hb x hx v hv)
  · intro x hx v hv
    obtain ⟨hw, hh, hu, hz, he, hbudget⟩ := good x hx v hv
    exact (herr _ _ _ _ η K hw hη hh hu hz he).trans hbudget

def jetPresentationBound {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (i : F) (bits D : ℕ) (rad : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ) (U : Matrix Y Y F) (A : ℝ) : Prop :=
  ∃ (a : X → (Fin d → ℕ) → F) (q : MvPolynomial σ F),
    U = shiftedJet S e p a ∧ q.totalDegree ≤ D ∧
    (∀ (ψ : F →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ A) ∧
    (∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i) ∧
    ∀ x (ψ : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => ψ (a x k) * (rad x ψ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (chart x ψ v) (MvPolynomial.map ψ q))

theorem jetPresentationBound.forget {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    {S : Finset (Fin d → ℕ)} {e : Y ≃ X × ↥S} {p : Equiv.Perm X}
    {i : F} {bits D : ℕ} {rad : X → (F →+* ℂ) → ℝ}
    {chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ} {U : Matrix Y Y F} {A : ℝ}
    (h : jetPresentationBound S e p i bits D rad chart U A) :
    jetPresentation S e p i bits D rad chart U := by
  obtain ⟨a,q,hu,hd,_,hden,hs⟩ := h
  exact ⟨a,q,hu,hd,hden,hs⟩

set_option maxHeartbeats 1800000 in
theorem rowOrbitLetterBound {σ F X Y : Type} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z)))
    (I H : X → Ideal (𝓞 F)) (rad height : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ x j, IntegralSeries (fun t : RowTests F d => t.1)
      (fun t l => (rad x t.1 : ℂ) * t.2.val l) (I x) (H x) J 1 (fun t => chart x t.1 t.2.val j))
    (hheight : ∀ x ψ, 1 ≤ height x ψ) (hrad : ∀ x ψ, 0 < rad x ψ) (hrad1 : ∀ x ψ, rad x ψ ≤ 1)
    (hbound : ∀ x ψ v, (∀ l, ‖v l‖ = 1) → ∀ u, ‖chart x ψ v u‖ ≤ height x ψ)
    (hm : ∀ x ∉ bad, rad x ρ = r)
    (hc : ∀ x ∉ bad, ∀ v, (∀ l, ‖v l‖ = 1) → chart x ρ v = z x v) :
    ∃ U : Matrix Y Y F,
      jetPresentationBound S e p i bits D rad chart U (B * Real.exp R + 2 / (2 : ℝ) ^ bits) ∧
      (∀ y x, let t := p.symm (e y).1
              IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} *
                ((I t)^D * (H t)^J * factorialIdeal J)) (U y x)) ∧
      (∀ (ψ : F →+* ℂ) y x, let t := p.symm (e y).1
                            ‖ψ (U y x)‖ ≤ (((D : ℝ) + 1) ^ Fintype.card σ *
                              (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * (height t ψ ^ D / rad t ψ ^ J)) ∧
      ∀ (ψ : F →+* ℂ) (Φ : Equiv.Perm X), ψ i = ρ i →
        (∀ x, rad x ψ = rad (Φ x) ρ) →
        (∀ x v, (∀ i, ‖v i‖ = 1) → chart x ψ v = chart (Φ x) ρ v) →
        ∃ L E : Matrix Y Y ℂ, U.map ψ = shiftedJet S e p (fun x => b (Φ x)) + L + E ∧
          L.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε / r ^ J := by
  obtain ⟨G,hG,hden,hsize⟩ := rowSeriesCost I H J rad height chart hz hheight hrad hrad1 hbound
  let a := fun x (q : MvPolynomial σ F) k => ∑ j ∈ q.support, q.coeff j * G x j k
  have ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)) := by
    intro x hx q v hv
    simpa only [a, hm x hx, hc x hx v hv] using hG x q ρ v hv
  obtain ⟨q,hq,hcoeff,den,mass,L,E,hL,hl,hE,_⟩ := chart_letterBound ρ i hi P Z M bits D J hd hB hW hP hZ
    S hj hη hr hr' hε z f h u e p bad good a b hp ha hb
  let t := fun y => p.symm (e y).1
  have hsub (k l : ↥S) : (∑ i, (k.val - l.val) i) ≤ J :=
    le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) (hj k.val k.property)
  have hh (y : Y) (ψ : F →+* ℂ) : 0 ≤ height (t y) ψ ^ D / rad (t y) ψ ^ J :=
    div_nonneg (pow_nonneg (le_trans zero_le_one (hheight _ _)) _) (pow_nonneg (hrad _ _).le _)
  have hcst := shiftedJet_rowChartCost S e p G ρ i hi bits q den _ hh mass
    (fun y => (I (t y))^D * (H (t y))^J * factorialIdeal J)
    (fun j hj' y l _ => (hden (t y) j _ (hsub (e y).2 l)).restrict (Ideal.mul_mono
      (Ideal.mul_mono (Ideal.pow_le_pow_right ((le_totalDegree hj').trans hq))
        (Ideal.pow_le_pow_right (hsub (e y).2 l))) (factorialIdeal_anti (hsub (e y).2 l))))
    (fun ψ j hj' y l _ => hsize (t y) ψ D j ((le_totalDegree hj').trans hq) _ (hsub (e y).2 l))
  refine ⟨shiftedJet S e p (fun x => a x q),⟨(fun x => a x q),q,rfl,hq,hcoeff,den,fun x => hG x q⟩,hcst.1,hcst.2,?_⟩
  intro ψ Φ hψ he hv
  exact rowOrbit S e Φ p ρ ψ rad hrad he chart G hG q (dyadicFixed ψ ρ hψ den)
    hv _ rfl b L E hL hl hE

end Q484.Readout
