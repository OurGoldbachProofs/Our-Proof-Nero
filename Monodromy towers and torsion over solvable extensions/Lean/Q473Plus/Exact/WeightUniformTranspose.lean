import Q473Plus.ShiftedFactorial
import Q473Plus.WeightDeep

namespace Q473Plus.Exact.Words
open NormedSpace Matrix
variable {p n : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem integralFactorialTerm (Z : Matrix (Fin n) (Fin n) ℤ_[p])
    (deep : ∃ a, Z = (p : ℤ_[p])^2 • a) (j : ℕ) :
    ∃ X, Z^j = (j.factorial : ℤ_[p]) • X := by
  match j with
  | 0 => exact ⟨1,by simp⟩
  | 1 => exact ⟨Z,by simp⟩
  | j+2 =>
    obtain ⟨z,h⟩ := Q473Plus.shifted_factorial_term Z deep j
    exact ⟨_,h⟩

theorem expTransposeIntegral
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (Z M : Matrix (Fin n) (Fin n) ℤ_[p]) (deep : ∃ a, Z = (p : ℤ_[p])^2 • a)
    (hm : ι M = exp (ι Z)) : ι M.transpose = exp (ι Z.transpose) := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  let F : Matrix (Fin n) (Fin n) ℤ_[p] →+ T × T :=
    { toFun := fun x => (ι x,ι x.transpose)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have cf : Continuous F := ci.prodMk (ci.comp continuous_id.matrix_transpose)
  have closed : IsClosed (F.range : Set (T × T)) := (isCompact_range cf).isClosed
  have b : ι Z ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,rfl⟩ := deep
    exact small a
  have bt : ι Z.transpose ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,rfl⟩ := deep
    rw [Matrix.transpose_smul]
    exact small _
  have member : (exp (ι Z),exp (ι Z.transpose)) ∈ F.range := by
    apply closed.mem_of_tendsto ((expSeries_hasSum_exp_of_mem_ball' (ι Z) b).prodMk
      (expSeries_hasSum_exp_of_mem_ball' (ι Z.transpose) bt))
    apply Filter.Eventually.of_forall
    intro s
    apply F.range.sum_mem
    intro j _
    obtain ⟨X,hx⟩ := integralFactorialTerm Z deep j
    have ht : Z.transpose ^ j = (j.factorial : ℤ_[p]) • X.transpose := by
      rw [← Matrix.transpose_pow,hx,Matrix.transpose_smul]
    refine ⟨X,Prod.ext ?_ ?_⟩
    · change ι X = (j.factorial : ℚ_[p])⁻¹ • (ι Z)^j
      rw [← map_pow,hx,Nat.cast_smul_eq_nsmul,map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ_[p] j.factorial (ι X),inv_smul_smul₀]
      exact_mod_cast Nat.factorial_ne_zero j
    · change ι X.transpose = (j.factorial : ℚ_[p])⁻¹ • (ι Z.transpose)^j
      rw [← map_pow,ht,Nat.cast_smul_eq_nsmul,map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ_[p] j.factorial (ι X.transpose),inv_smul_smul₀]
      exact_mod_cast Nat.factorial_ne_zero j
  obtain ⟨X,hX⟩ := member
  have eq : X = M := inj ((congrArg Prod.fst hX).trans hm.symm)
  subst X
  exact congrArg Prod.snd hX

theorem expInverseTranspose
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    {t : ℕ} (ht : 2*n ≤ t)
    {Z : Matrix (Fin n) (Fin n) ℤ_[p]} (hz : Z ∈ weightSL (p : ℤ_[p]) n t)
    (M : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ) (hm : ι M.val = exp (ι Z)) :
    ι (M⁻¹).val.transpose = exp (ι (-Z.transpose)) := by
  have deep := Q473Plus.weight_deep ht hz
  obtain ⟨a,ha⟩ := deep
  have neg : ∃ b, -Z = (p : ℤ_[p])^2 • b := ⟨-a,by rw [ha,smul_neg]⟩
  have h : ι Z ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    rw [ha]
    exact small _
  have h' : -ι Z ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using h
  have inv : ι (M⁻¹).val = exp (ι (-Z)) := by
    have u : exp (ι Z) * exp (-ι Z) = 1 := by
      rw [← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right h h',
        add_neg_cancel,exp_zero]
    rw [map_neg]
    calc
      _ = ι (M⁻¹).val * (exp (ι Z) * exp (-ι Z)) := by rw [u,mul_one]
      _ = _ := by rw [← mul_assoc,← hm,← map_mul,Units.inv_mul,map_one,one_mul]
  simpa only [Matrix.transpose_neg] using expTransposeIntegral ι ci inj small (-Z) (M⁻¹).val neg inv

end Q473Plus.Exact.Words
