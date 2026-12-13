import Mathlib
open MeasureTheory Filter
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
local notation "H" => (Lp ℂ 2 μ)

private theorem mkFamily (f : ℕ → Ω → ℂ) (hf : ∀ n, Measurable (f n))
    (bound : ∀ n x, ‖f n x‖ ≤ 1) :
    ∃ a : ℕ → H, (∀ n, ‖a n‖ ≤ 1) ∧ ∀ n, ∀ᵐ x ∂μ, a n x = f n x := by
  have hm (n : ℕ) : MemLp (f n) 2 μ :=
    MemLp.of_bound (hf n).aestronglyMeasurable 1 (ae_of_all _ (bound n))
  refine ⟨fun n => (hm n).toLp _, ?_, fun n => (hm n).coeFn_toLp⟩
  intro n
  suffices h : ‖(hm n).toLp _‖ ≤ (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * 1 by simpa [measureUnivNNReal] using h
  apply Lp.norm_le_of_ae_bound zero_le_one
  filter_upwards [(hm n).coeFn_toLp] with x hx
  rw [hx]
  exact bound n x

theorem weak_corr (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (U : H ≃ₗᵢ[ℂ] H)
    (pos : ∀ n : ℕ, ∀ f : H, ∀ᵐ x ∂μ, ((U^n) f) x = f (T n x))
    (neg : ∀ n : ℕ, ∀ f : H, ∀ᵐ x ∂μ, ((U.symm^n) f) x = f (T (-↑n) x))
    (u w : Ω → ℂ) (hu : Measurable u) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (uLp : H) (eu : ∀ᵐ x ∂μ, uLp x = u x)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ a L R : ℕ → H, (∀ n, ‖a n‖ ≤ 1) ∧ (∀ j, ‖R j‖ ≤ 1) ∧
      (∀ j n, inner ℂ (a (n+j)) (a n) = star (z^j) * inner ℂ (L j) ((U^(2*n)) (R j))) ∧
      (∀ e : H, ∃ y : H, ∀ j : ℕ, inner ℂ (L j) e = inner ℂ ((U.symm ^ j) uLp) y) ∧
      ∀ n, ∀ᵐ x ∂μ, a n x = z^n * u (T (-↑n) x) * w (T n x) := by
  have mult {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  have ht := fun i => (hT i).measurable
  obtain ⟨a,ba,ea⟩ := mkFamily (μ := μ) (fun (n : ℕ) x => z^n * u (T (-↑n) x) * w (T n x))
    (fun n => (measurable_const.mul (hu.comp (ht _))).mul (hw.comp (ht _)))
    (fun n x => mult (mult (by simp [hz]) (bu _)) (bw _))
  obtain ⟨L,_,el⟩ := mkFamily (μ := μ) (fun (j : ℕ) x => u (T (-↑j) x) * star (u x))
    (fun j => (hu.comp (ht _)).mul (continuous_star.measurable.comp hu))
    (fun j x => mult (bu _) (by simpa using bu x))
  obtain ⟨R,br,er⟩ := mkFamily (μ := μ) (fun (j : ℕ) x => star (w (T j x)) * w x)
    (fun j => (continuous_star.measurable.comp (hw.comp (ht _))).mul hw)
    (fun j x => mult (by simpa using bw (T j x)) (bw _))
  refine ⟨a,L,R,ba,br,?_,?_,ea⟩
  · intro j n
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    let F := fun x => inner ℂ (a (n+j) x) (a n x)
    have hm : AEStronglyMeasurable F μ :=
      (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
    have eq : (∫ x, F x ∂μ) = ∫ x, F (T n x) ∂μ := by
      calc
        _ = ∫ x, F x ∂μ.map (T n) := by rw [(hT n).map_eq]
        _ = _ := integral_map (ht _).aemeasurable (by rwa [(hT n).map_eq])
    rw [show (∫ x, inner ℂ (a (n+j) x) (a n x) ∂μ) = _ from eq]
    apply integral_congr_ae
    filter_upwards [(hT n).quasiMeasurePreserving.ae (ea (n+j)),
      (hT n).quasiMeasurePreserving.ae (ea n), el j, pos (2*n) (R j),
      (hT (↑(2*n : ℕ))).quasiMeasurePreserving.ae (er j)] with x ha hb hl hp hr
    have unit : z^n * star (z^n) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [hz]
    unfold F
    rw [ha,hb,hl,hp,hr]
    simp only [grp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show -(↑n + ↑j : ℤ) + ↑n = -↑j by ring, neg_add_cancel, idT,
      show (↑n + ↑j : ℤ) + ↑n = ↑j + 2*↑n by ring,
      show (↑n + ↑n : ℤ) = 2*↑n by ring, RCLike.inner_apply,starRingEnd_apply, pow_add, star_mul, star_star]
    linear_combination star (z^j) * u x * star (u (T (-↑j) x)) * star (w (T (↑j + 2*↑n) x)) * w (T (2*↑n) x) * unit
  · intro e
    have hm : MemLp (fun x => u x * e x) 2 μ := by
      apply (Lp.memLp e).mono (hu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable e))
      filter_upwards with x
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bu x)
    refine ⟨hm.toLp _,?_⟩
    intro j
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [el j,hm.coeFn_toLp,neg j uLp,
      (hT (-↑j)).quasiMeasurePreserving.ae eu] with x hl hy hn h
    simp only [hl,hy,hn,h,RCLike.inner_apply,starRingEnd_apply,star_mul,star_star]
    ring
#print axioms weak_corr
end Sym.Average
