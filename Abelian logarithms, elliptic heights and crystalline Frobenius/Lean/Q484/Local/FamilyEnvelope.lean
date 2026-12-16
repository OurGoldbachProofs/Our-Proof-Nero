import Q484.Local.LiftEnvelope

namespace Q484.Local
open scoped NumberField
open NumberField MvPolynomial Q484.Smooth

variable {K I T V : Type*} [Field K] [NumberField K] [Fintype I]

/-- The index V may be a dependent pair of a frequency and a receiving
place. Both envelopes are chosen before any index is specified. -/
theorem family_lift_envelope (p e : ℕ) (hp : 0 < p)
    (L : V → Matrix I I K) (D : Ideal (𝓞 K))
    (hd : D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)})
    (clear : ∀ v i j, IdealClears D (L v i j))
    {F : V → Type*} [∀ v, Field (F v)] (E : ∀ v, Matrix I I (F v))
    (B : ℝ) (arch : ∀ v i j (σ : K →+* ℂ),
      ‖σ (L v i j)‖ ≤ ((E v).rank : ℝ) * B ^ 2) :
    jointEnvelope (K := K) (fun x => ∃ v i j, L v i j = x)
      (2 * (e : ℝ) * Real.log p + Real.log (max 1 ((Fintype.card I : ℝ) * B ^ 2))) := by
  apply lift_joint_envelope p e hp L D hd clear
  intro v i j σ
  exact (arch v i j σ).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (E v).rank_le_card_width) (sq_nonneg _))

theorem family_output_envelope (P : V → Matrix I I (MvPolynomial T K))
    (U L : V → Matrix I I K) (H G R : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ v i j d, (P v i j).coeff d = x) H)
    (hU : jointEnvelope (K := K) (fun x => ∃ v i j, U v i j = x) G)
    (hL : jointEnvelope (K := K) (fun x => ∃ v i j, L v i j = x) R) :
    jointEnvelope (K := K) (fun x => ∃ v i j d,
      ((P v * (U v).map C + (L v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + G + R + Real.log ((Fintype.card I : ℝ) + 1)) := by
  obtain ⟨p,a,hp,ha,pf,pa,pc⟩ := hP
  obtain ⟨u,b,hu,hb,uf,ua,uc⟩ := hU
  obtain ⟨l,c,hl,hc,lf,la,lc⟩ := hL
  refine ⟨fun v => p v + u v + l v,
    fun v => a v + b v + c v + Real.log ((Fintype.card I : ℝ) + 1),
    fun v => add_nonneg (add_nonneg (hp v) (hu v)) (hl v),
    fun v => add_nonneg (add_nonneg (add_nonneg (ha v) (hb v)) (hc v))
      (Real.log_nonneg (by simp)), ?_, ?_, ?_⟩
  · rintro v _ ⟨w,i,j,d,rfl⟩
    exact corrected_coeff_finite v (P w) (U w) (L w) (hp v) (hu v) (hl v)
      (fun i j d => pf v _ ⟨w,i,j,d,rfl⟩) (fun i j => uf v _ ⟨w,i,j,rfl⟩)
      (fun i j => lf v _ ⟨w,i,j,rfl⟩) i j d
  · rintro v _ ⟨w,i,j,d,rfl⟩
    exact corrected_coeff_arch v.embedding (P w) (U w) (L w) (ha v) (hb v) (hc v)
      (fun i j d => pa v _ ⟨w,i,j,d,rfl⟩) (fun i j => ua v _ ⟨w,i,j,rfl⟩)
      (fun i j => la v _ ⟨w,i,j,rfl⟩) i j d
  · intro s
    rw [coefficientCost_output]
    exact add_le_add (add_le_add (add_le_add (pc s) (uc s)) (lc s)) le_rfl

theorem family_corrected_envelope (P : V → Matrix I I (MvPolynomial T K))
    (L : V → Matrix I I K) (H R : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ v i j d, (P v i j).coeff d = x) H)
    (hL : jointEnvelope (K := K) (fun x => ∃ v i j, L v i j = x) R) :
    jointEnvelope (K := K) (fun x => ∃ v i j d,
      ((P v + (L v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + R + Real.log 2) := by
  classical
  have hadd (d : T →₀ ℕ) (q r : MvPolynomial T K) :
      (q + r).coeff d = q.coeff d + r.coeff d := rfl
  obtain ⟨p,a,hp,ha,pf,pa,pc⟩ := hP
  obtain ⟨l,c,hl,hc,lf,la,lc⟩ := hL
  refine ⟨fun v => p v + l v, fun v => a v + c v + Real.log 2,
    fun v => add_nonneg (hp v) (hl v),
    fun v => add_nonneg (add_nonneg (ha v) (hc v)) (Real.log_nonneg (by norm_num)),
    ?_, ?_, ?_⟩
  · rintro v _ ⟨w,i,j,d,rfl⟩
    rw [Matrix.add_apply, Matrix.map_apply, hadd, coeff_C]
    refine (map_add_le_max v _ _).trans (max_le ?_ ?_)
    · exact (pf v _ ⟨w,i,j,d,rfl⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hl v)))
    · split
      · exact (lf v _ ⟨w,i,j,rfl⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp v)))
      · rw [map_zero]; exact (Real.exp_pos _).le
  · rintro v _ ⟨w,i,j,d,rfl⟩
    rw [Matrix.add_apply, Matrix.map_apply, hadd, coeff_C, map_add,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_two]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (pa v _ ⟨w,i,j,d,rfl⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hc v)))
    · split
      · exact (la v _ ⟨w,i,j,rfl⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha v)))
      · rw [map_zero, norm_zero]; exact (Real.exp_pos _).le
  · intro s
    have h := coefficientCost_add s p l a c
    have eq : coefficientCost s (fun v => p v + l v) (fun v => a v + c v + Real.log 2) =
        coefficientCost s (fun v => p v + l v) (fun v => a v + c v) + Real.log 2 := by
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [eq, h]
    exact add_le_add (add_le_add (pc s) (lc s)) le_rfl

end Q484.Local
