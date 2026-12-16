import Q484.Spectral.HalfPerimeter
import Q484.Tensor.PlanarWidth

namespace Q484.Spectral
noncomputable section
open Q484.Tensor

def direction (d : Bool × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := if d.1 then proj d.2 p else -proj d.2 p
  map_add' p q := by
    simp only [proj, Prod.fst_add, Prod.snd_add]
    split <;> ring
  map_smul' a p := by
    simp only [proj, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    split <;> ring

@[simp] theorem direction_true (θ : ℝ) (p : ℝ × ℝ) :
    direction (true,θ) p = proj θ p := rfl

@[simp] theorem direction_false (θ : ℝ) (p : ℝ × ℝ) :
    direction (false,θ) p = -proj θ p := rfl

theorem direction_flip (d : Bool × ℝ) (p : ℝ × ℝ) :
    direction (!d.1,d.2) p = -direction d p := by
  rcases d with ⟨_|_,θ⟩ <;> simp

theorem direction_continuous (b : Bool) (p : ℝ × ℝ) :
    Continuous (fun θ : ℝ => direction (b,θ) p) := by
  cases b
  · exact (proj_continuous p).neg
  · exact proj_continuous p

theorem direction_measurable (p : ℝ × ℝ) :
    Measurable (fun d : Bool × ℝ => direction d p) := by
  have hs : MeasurableSet {d : Bool × ℝ | d.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hp : Measurable (fun d : Bool × ℝ => proj d.2 p) :=
    (proj_continuous p).measurable.comp measurable_snd
  exact Measurable.ite hs hp hp.neg

theorem direction_sub_le (d : Bool × ℝ) (p q : ℝ × ℝ) :
    direction d p - direction d q ≤ cartesianLength p q := by
  rw [← map_sub]
  apply le_trans (le_abs_self _)
  unfold cartesianLength
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rcases d with ⟨b,θ⟩
  have h : (proj θ (p-q))^2 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 := by
    simp only [proj, Prod.fst_sub, Prod.snd_sub]
    have ht := Real.sin_sq_add_cos_sq θ
    have he := congrArg (fun t : ℝ => ((p.1-q.1)^2 + (p.2-q.2)^2) * t) ht
    linarith only [he, sq_nonneg ((p.1-q.1)*Real.sin θ - (p.2-q.2)*Real.cos θ)]
  cases b <;> simpa only [direction_false, direction_true, neg_sq] using h

end
end Q484.Spectral
