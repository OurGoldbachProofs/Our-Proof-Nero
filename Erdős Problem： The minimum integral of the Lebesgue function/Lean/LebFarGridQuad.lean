import LebBase
open Real MeasureTheory
noncomputable section
namespace Leb.Grid
def mode (k : ℤ) (s : ℝ) := Complex.exp ((k:ℂ)*s*Complex.I)
lemma mode_add (k : ℤ) (s t : ℝ) : mode k (s+t) = mode k s * mode k t := by
  simp only [mode, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring
lemma per (k : ℤ) : Function.Periodic (mode k) (2*π) := by
  intro s
  rw [mode_add]
  have e : mode k (2*π) = 1 := by
    unfold mode
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast; ring
  rw [e,mul_one]

variable {n : ℕ} {k : ℤ}

lemma neq (hn : 0 < n) (hk : |k| < 2*(n:ℤ)) (ne : k ≠ 0) :
    mode k (π/n) ≠ 1 := by
  intro h
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.mul_re] at hi
  have nz : (n:ℝ) ≠ 0 := by positivity
  have pz := Real.pi_ne_zero
  have e : (k:ℝ) = m * (2*(n:ℝ)) := by
    field_simp at hi
    linarith
  have he : k = m * (2*(n:ℤ)) := by exact_mod_cast e
  have hm0 : m ≠ 0 := by intro z; simp [z] at he; contradiction
  rw [he,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2*(n:ℤ) by omega)] at hk
  exact (not_lt_of_ge (le_mul_of_one_le_left (by omega : (0:ℤ) ≤ 2*(n:ℤ))
    (show 1 ≤ |m| by have := abs_pos.mpr hm0; omega))) hk

lemma discrete (hn : 0 < n) (hk : |k| < 2*(n:ℤ)) (ne : k ≠ 0) :
    ∑ j : Fin n × Bool, mode k (phi (zeros n) j) = 0 := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  let t := fun i : ℕ => ((i:ℝ)+1/2) * (π/n)
  have ang (i : Fin n) : arccos (zeros n i) = t i := by
    have l : (i:ℝ)+1/2 ≤ n := by
      have a : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      linarith
    unfold zeros angle
    rw [arccos_cos (by positivity) ((div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
      (by nlinarith [Real.pi_pos]))]
    unfold t; ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, phi, ang, Bool.false_eq_true, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i => mode k (t i) + mode k (-t i))]
  let u := fun i : ℕ => mode k (t i) - mode k (π/n - t i)
  have step (i : ℕ) :
      (mode k (π/n)-1)*(mode k (t i) + mode k (-t i)) = u (i+1) - u i := by
    have e : t (i+1) = π/n + t i := by unfold t; push_cast; ring
    unfold u
    rw [e,show π/n-(π/n+t i) = -t i by ring,sub_eq_add_neg (π/n) (t i),mode_add,mode_add]
    ring
  have zero : u 0 = 0 := by
    unfold u
    rw [show π/n-t 0=t 0 by unfold t; push_cast; ring,sub_self]
  have endpt : u n = 0 := by
    unfold u
    rw [show t n = π/n-t n + 2*π by unfold t; field_simp; ring]
    rw [per k,show π/n-(π/n-t n+2*π)=π/n-t n by unfold t;field_simp;ring,sub_self]
  apply (mul_eq_zero.mp (show (mode k (π/n)-1) * _ = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (neq hn hk ne))
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_range_sub,endpt,zero,sub_self]
end Leb.Grid
open Real MeasureTheory
noncomputable section
namespace Leb.Grid
variable {n : ℕ} {k : ℤ}
lemma vanish (hn : 0 < n) (hk : |k| < 2*(n:ℤ)) (ne : k ≠ 0)
    (g : ℝ → ℂ) (hg : Function.Periodic g (π/n)) :
    (∫ s in (-π)..π, mode k s * g s) = 0 := by
  have p : Function.Periodic g (2*π) := by
    have a := hg.nsmul (2*n)
    rw [nsmul_eq_mul,show ((2*n:ℕ):ℝ)*(π/n)=2*π by push_cast;field_simp] at a
    exact a
  let f := fun s => mode k s * g s
  have pf : Function.Periodic f (2*π) := by
    intro s; unfold f; rw [per k s,p s]
  have a := pf.intervalIntegral_add_eq (-π + π/n) (-π)
  rw [show -π+π/n+2*π=π+π/n by ring,show -π+2*π=π by ring,
    ← intervalIntegral.integral_comp_add_right] at a
  have e (s : ℝ) : f (s+π/n) = mode k (π/n) * f s := by
    unfold f; rw [hg s,mode_add]; ring
  simp_rw [e] at a
  rw [intervalIntegral.integral_const_mul] at a
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (by rw [one_mul,a,sub_self]))).resolve_left
    (sub_ne_zero.mpr (neq hn hk ne))

lemma mass (hn : 0 < n) :
    (∫ s in (-π)..π, |Real.cos ((n:ℝ)*s)|) = 4 := by
  have h : Function.Periodic (fun s => |Real.cos s|) π := by
    intro s; simp [Real.cos_add_pi]
  have m : (∫ s in (-(π/2))..π/2, |Real.cos s|) = 2 := by
    have a : (∫ s in (-(π/2))..π/2, |Real.cos s|) =
        ∫ s in (-(π/2))..π/2, Real.cos s := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1],hx.2⟩)
    rw [a,integral_cos,Real.sin_neg,Real.sin_pi_div_two]; ring
  have e := h.intervalIntegral_add_zsmul_eq (2*(n:ℤ)) ((n:ℝ)*(-π))
    (fun _ _ => Real.continuous_cos.abs.intervalIntegrable _ _)
  rw [h.intervalIntegral_add_eq ((n:ℝ)*(-π)) (-(π/2)),
    show -(π/2)+π=π/2 by ring,m,zsmul_eq_mul,zsmul_eq_mul] at e
  push_cast at e
  rw [show (n:ℝ)*(-π)+2*n*π=n*π by ring] at e
  rw [intervalIntegral.integral_comp_mul_left (fun s => |Real.cos s|) (by positivity : (n:ℝ)≠0),
    e,smul_eq_mul]
  field_simp
  <;> ring
end Leb.Grid
open Real MeasureTheory
noncomputable section
namespace Leb
open Grid
variable {n : ℕ}
lemma grid_quad_mode (hn : 0 < n) (k : ℤ) (hk : |k| < 2*(n:ℤ)) :
    (∑ j : Fin n × Bool, mode k (phi (zeros n) j)) / n =
      (1/(π:ℂ)) * (∫ s in (-π)..π, mode k s) ∧
    (∫ s in (-π)..π, mode k s * (|Real.cos (n*s)|:ℝ)) =
      (2/(π:ℂ)) * (∫ s in (-π)..π, mode k s) := by
  by_cases h : k = 0
  · subst k
    have hz : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [mode,Int.cast_zero,zero_mul,Complex.exp_zero,one_mul,
      intervalIntegral.integral_const, intervalIntegral.integral_ofReal,mass hn,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Complex.real_smul]
    push_cast
    constructor <;> field_simp <;> ring
  · have e : (∫ s in (-π)..π, mode k s) = 0 := by
      simpa using vanish hn hk h (fun _ => 1) (fun _ => rfl)
    rw [discrete hn hk h,e,zero_div,mul_zero,mul_zero]
    refine ⟨rfl,vanish hn hk h _ ?_⟩
    intro s
    dsimp only
    rw [show (n:ℝ)*(s+π/n)=n*s+π by field_simp,Real.cos_add_pi,abs_neg]

theorem grid_quad {n : ℕ} (hn : 0 < n) {α : Type*} [Fintype α] (k : α → ℤ) (c : α → ℂ)
    (hk : ∀ i, |k i| < 2*(n:ℤ)) (f : ℝ → ℂ)
    (hf : ∀ s : ℝ, f s = ∑ i, c i * Complex.exp ((k i:ℂ) * s * Complex.I)) :
    (∑ j : Fin n × Bool, f (phi (zeros n) j)) / n = (1/(π:ℂ)) * (∫ s in (-π)..π, f s) ∧
    (∫ s in (-π)..π, f s * (|Real.cos (n*s)|:ℝ)) = (2/(π:ℂ)) * (∫ s in (-π)..π, f s) := by
  have H (s : ℝ) : f s = ∑ i, c i * mode (k i) s := hf s
  have h1 (i : α) : Continuous (fun s => c i * mode (k i) s) := by unfold mode; fun_prop
  have h2 (i : α) : Continuous (fun s : ℝ => c i * mode (k i) s * (|Real.cos (n*s)|:ℝ)) :=
    (h1 i).mul (by fun_prop)
  simp_rw [H]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h1 i).intervalIntegrable _ _)]
  constructor
  · rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_div_assoc,(grid_quad_mode hn (k i) (hk i)).1,
      intervalIntegral.integral_const_mul]
    ring
  · simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (h2 i).intervalIntegrable _ _),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,(grid_quad_mode hn (k i) (hk i)).2,
      intervalIntegral.integral_const_mul]
    ring
#print axioms grid_quad
end Leb
