import Q484.Local.LiftEnvelope
import Q484.Tensor.UniformWave

namespace Q484.Quant
open Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem wave_sum_finite (v : FinitePlace F) (s : Finset ℕ) (f : ℕ → F)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ∈ s, v (f k) ≤ B) :
    v (∑ k ∈ s, f k) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (map_add_le_max v _ _).trans (max_le (h x (by simp))
      (ih (fun k hk => h k (by simp [hk]))))

set_option maxHeartbeats 3000000 in
theorem station_wave_envelope {I J V : Type} {rows window : ℕ}
    (places : Finset (Ideal (𝓞 F))) (y : ℝ) (bits : ℕ)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix I I F)
    (out : Matrix J I F) (input : Matrix I J F)
    (op : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (hindex : ∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    {A B D H : ℝ}
    (hw' : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ A)
    (hoff' : ∀ t (τ : F →+* ℂ) i j, ‖τ (offset t i j)‖ ≤ B)
    (hout' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ D)
    (hi' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ D)
    (hop : jointEnvelope (K := F) (fun z => ∃ v : ↥places, ∃ u : waveDomain rows window y,
      ∃ i j d, (op v.val u.1.1 u.1.2 i j).coeff d = z) H) :
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (index t k)) + (offset t).map C
    ∀ v ∈ places, jointEnvelope (K := F) (fun x =>
      (∃ z i j r, (poly v z i j).coeff r = x) ∨
      (∃ i j r, (C (out i j) : MvPolynomial V F).coeff r = x) ∨
      (∃ i j r, (C (input i j) : MvPolynomial V F).coeff r = x))
      (H + (Real.log (((2 : ℕ)^bits)^2 : ℕ) + Real.log (max 1 (max A (max B D)))) +
        Real.log (((waveIndices y).card : ℝ)+1)) := by
  intro poly v hv
  let family := fun x : F => (∃ t k, w t k = x) ∨ (∃ t i j, offset t i j = x) ∨
    (∃ i j, out i j = x) ∨ (∃ i j, input i j = x)
  have hs := principal_joint_envelope family (((2 : ℕ)^bits)^2) (by positivity)
    (max A (max B D)) (by
      have hsub : (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2 ≤
          Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} := by rw [pow_two]; exact Ideal.mul_le_left
      rw [Nat.cast_pow ((2 : ℕ)^bits) 2, ← Ideal.span_singleton_pow]
      rintro _ (⟨t,k,rfl⟩ | ⟨t,i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
      · exact (hw t k).restrict hsub
      · exact hoff t i j
      · exact (hout i j).restrict hsub
      · exact (hi i j).restrict hsub) (by
      rintro _ (⟨t,k,rfl⟩ | ⟨t,i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩) τ
      · exact (hw' t k τ).trans (le_max_left _ _)
      · exact (hoff' t τ i j).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hout' τ i j).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (hi' τ i j).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hop
  obtain ⟨g,b,hg,hb,sf,sa,sc⟩ := hs
  have hlog : 0 ≤ Real.log (((waveIndices y).card : ℝ)+1) := Real.log_nonneg (by simp)
  have hcoeff (t i j r) : (poly v t i j).coeff r =
      (∑ k ∈ waveIndices y, w t k * (op v t (index t k) i j).coeff r) +
        (C (offset t i j) : MvPolynomial V F).coeff r := by
    have hadd (p q : MvPolynomial V F) : (p + q).coeff r = p.coeff r + q.coeff r := rfl
    simp only [poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, hadd, coeff_sum, coeff_C_mul]
  refine ⟨fun l => f l + g l, fun l => a l + b l + Real.log (((waveIndices y).card : ℝ)+1),
    fun l => add_nonneg (hf l) (hg l), fun l => add_nonneg (add_nonneg (ha l) (hb l)) hlog,
    ?_, ?_, ?_⟩
  · intro l
    have hconst (x : F) (hx : family x) (r : V →₀ ℕ) :
        l ((C x : MvPolynomial V F).coeff r) ≤ Real.exp (f l + g l) := by
      rw [coeff_C]
      split
      · exact (sf l _ hx).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf l)))
      · rw [map_zero]; positivity
    rintro _ (⟨t,i,j,r,rfl⟩ | ⟨i,j,r,rfl⟩ | ⟨i,j,r,rfl⟩)
    · rw [hcoeff]
      refine (map_add_le_max l _ _).trans (max_le (wave_sum_finite l _ _ (by positivity) ?_)
        (hconst _ (.inr (.inl ⟨t,i,j,rfl⟩)) r))
      intro k hk
      rw [map_mul, Real.exp_add, mul_comm (Real.exp _)]
      exact mul_le_mul (sf l _ (.inl ⟨t,k,rfl⟩))
        (cf l _ ⟨⟨v,hv⟩,⟨(t,index t k),hindex t k hk⟩,i,j,r,rfl⟩)
        (NonnegHomClass.apply_nonneg l _) (Real.exp_pos _).le
    · exact hconst _ (.inr (.inr (.inl ⟨i,j,rfl⟩))) r
    · exact hconst _ (.inr (.inr (.inr ⟨i,j,rfl⟩))) r
  · intro l
    have hconst (x : F) (hx : family x) (r : V →₀ ℕ) :
        ‖l.embedding ((C x : MvPolynomial V F).coeff r)‖ ≤ Real.exp (a l + b l) := by
      rw [coeff_C]
      split
      · exact (sa l _ hx).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha l)))
      · rw [map_zero, norm_zero]; positivity
    rintro _ (⟨t,i,j,r,rfl⟩ | ⟨i,j,r,rfl⟩ | ⟨i,j,r,rfl⟩)
    · rw [hcoeff, map_add, map_sum, Real.exp_add, Real.exp_log (by positivity), mul_add, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
        (hconst _ (.inr (.inl ⟨t,i,j,rfl⟩)) r))
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro k hk
      rw [map_mul, norm_mul, Real.exp_add, mul_comm (Real.exp _)]
      exact mul_le_mul (sa l _ (.inl ⟨t,k,rfl⟩))
        (ca l _ ⟨⟨v,hv⟩,⟨(t,index t k),hindex t k hk⟩,i,j,r,rfl⟩)
        (norm_nonneg _) (Real.exp_pos _).le
    · exact (hconst _ (.inr (.inr (.inl ⟨i,j,rfl⟩))) r).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right hlog))
    · exact (hconst _ (.inr (.inr (.inr ⟨i,j,rfl⟩))) r).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right hlog))
  · intro s
    have h := add_le_add (cc s) (sc s)
    rw [← coefficientCost_add] at h
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, ← add_assoc] at h ⊢
    exact add_le_add h le_rfl

end Q484.Quant

