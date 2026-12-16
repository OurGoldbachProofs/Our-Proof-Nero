import Q484.Signed.CMMarkJet
import Q484.Local.EnvelopeIdeal
import Q484.Criterion.GreedyFactors

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth Q484.Local Q484.Tensor NumberField IsDedekindDomain MvPolynomial

variable {F I G D V Ξ : Type} [Field F] [NumberField F]

theorem cm_corrected_ideal [Fintype I] (raw : Ξ → Matrix I I (MvPolynomial V F))
    (corr : Matrix I I F) {H : ℝ}
    (hc : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * corr.map C : Matrix I I (MvPolynomial V F)) i j).coeff d = z) H) :
    ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ H ∧
      ∀ (π : Equiv.Perm I) u i j d,
        IdealClears J ((waveShear π (raw u * corr.map C) i j).coeff d) := by
  obtain ⟨J,hJ,hb,hi⟩ := jointEnvelope.ideal hc
  exact ⟨J,hJ,hb,fun π u i j d => hi _ ⟨u,π i,π j,d,rfl⟩⟩

theorem cm_correction_factorial (T c : ℕ) : T.factorial ^ c ∣ (c*T).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul ih (dvd_refl _)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

variable [DecidableEq G] [DecidableEq D] {t : G → ℕ} {T B c : ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D) (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g))) (M : G → FinitePlace F → ℝ)
    (ht : ∀ g, t g ≤ T) (hc : ∀ g l, (bad g l).card ≤ c) (hm : ∀ g l, 1 ≤ M g l)
    (hv : ∀ g (l : FinitePlace F) h j,
      l (rowLagrange (rowNode F) (bad g l) c h j - U g h j) ≤ (l ((2 : F)^B))⁻¹ / M g l)

include ht hc hm hv in
set_option maxHeartbeats 1600000 in
theorem cm_correction_integral (i j : I) :
    ∃ z : 𝓞 F, ((2^B * (c*T).factorial : ℕ) : F) *
      sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)) i j =
      algebraMap (𝓞 F) F z := by
  let C₀ := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g))
  have clear (l : FinitePlace F) :
      l (((2^B * (c*T).factorial : ℕ) : F) * C₀ i j) ≤ Real.exp 0 := by
    have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
    have hn (n : ℕ) : l (n : F) ≤ 1 := hna.apply_natCast_le_one (by simp) (map_one l)
    have ha : l ((2 : F)^B) ≤ 1 := by simpa using hn (2^B)
    have hb : l (((c*T).factorial : F)) ≤ 1 := hn _
    have pa : 0 < l ((2 : F)^B) := l.val.pos (pow_ne_zero B (by norm_num : (2 : F) ≠ 0))
    have pb : 0 < l (((c*T).factorial : F)) :=
      l.val.pos (by exact_mod_cast Nat.factorial_ne_zero (c*T))
    let R := max (l (((c*T).factorial : F)))⁻¹ (l ((2 : F)^B))⁻¹
    have hr : 1 ≤ R := le_max_of_le_right (by rw [← one_div,le_div_iff₀ pa,one_mul]; exact ha)
    have hu (g : G) (a b) : l (U g a b) ≤ R := by
      refine (receiving_approx_finite (U g) (bad g) (M g) B (hc g) (hv g) l a b).trans
        (max_le_max ?_ (div_le_self (inv_nonneg.mpr pa.le) (hm g l)))
      apply (finite_factorial_inv_le l (ht g) c).trans
      apply inv_anti₀ pb
      obtain ⟨r,hr'⟩ := cm_correction_factorial T c
      rw [hr',Nat.cast_mul,Nat.cast_pow,map_mul]
      exact mul_le_of_le_one_right (l.val.nonneg _) (hn r)
    have hC : l (C₀ i j) ≤ R := by
      letI := l.val.toNormedField
      exact (receiving_sumGrid_bound (c := fun _ => c) (RingHom.id F)
        (fun x y => map_add_le_max l x y) idx U R (zero_le_one.trans hr) hu i j).trans
        (max_eq_right hr).le
    rw [Real.exp_zero,map_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul]
    refine (mul_le_mul_of_nonneg_left hC (mul_nonneg pa.le pb.le)).trans ?_
    unfold R
    rw [mul_max_of_nonneg _ _ (mul_nonneg pa.le pb.le)]
    apply max_le
    · rw [mul_assoc,mul_inv_cancel₀ pb.ne',mul_one]
      exact ha
    · rw [mul_right_comm,mul_inv_cancel₀ pa.ne',one_mul]
      exact hb
  have hint : ((2^B * (c*T).factorial : ℕ) : F) * C₀ i j ∈ (algebraMap (𝓞 F) F).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro p
    simpa using envelopeVal_le p _ (fun _ => 0) clear
  obtain ⟨z,hz⟩ := hint
  exact ⟨z,hz.symm⟩

include ht hc hm hv in
theorem cm_mark_correction {A J L : Type} [NormedField L] [Nonempty (MarkParam A J)]
    (π : Equiv.Perm I) (a : A → F) (φ : MvPolynomial (MarkParam A J) F →+* L)
    (R : MarkParam A J → ℝ) (σ : F →+* L) (hφ : ∀ x, φ (C x) = σ x)
    {base N factor cut deg jet : ℕ} {H : ℝ}
    (he : 2 ∣ base) (hk : c*T ≤ jet) (hu : B ≤ deg+jet) (hH : 0 ≤ H)
    (bound : ∀ i j, ‖σ (sumGrid idx (fun g =>
      reindexedCorrection (Equiv.refl _) (U g)) i j)‖ ≤ H) :
    MatrixExpansion a φ R base N factor cut deg jet H
      ((waveShear π (sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)))).map σ) := by
  refine cm_constant_expansion a φ R σ hφ _ hk hu (Nat.zero_le _) hH ?_
    (fun i j => bound (π i) (π j))
  intro i j
  obtain ⟨z,hz⟩ := cm_correction_integral idx U bad M ht hc hm hv (π i) (π j)
  obtain ⟨r,hr⟩ := pow_dvd_pow_of_dvd he B
  refine ⟨(r : 𝓞 F) * z,?_⟩
  rw [pow_zero,mul_one,hr,mul_right_comm (2^B),Nat.cast_mul,mul_right_comm,
    map_mul,map_natCast,mul_comm (r : F),← hz]
  rfl

end Q484.Signed
