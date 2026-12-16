import Q484.Tensor.ProbeTriple
import Q484.Tensor.ProjectionPlanar
import Q484.Spectral.HalfPerimeter

namespace Q484.Tensor
open Q484.Spectral Real MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {D J : Type} [MeasurableSpace D] [Fintype J] {r : ℕ}
    {μ : Measure D} {g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ} {w : ℝ}

private theorem probeUnivEq {α : Type} (a b : Fintype α) :
    @Finset.univ α a = @Finset.univ α b := by
  rw [Subsingleton.elim a b]

theorem probeTripleWeightδ {R : ℕ} (P : J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (hx : ∀ p, x (idx p) = p.val)
    (hw : (∑ e, (log ((P e).m : ℝ) / log 2) * δ (x '' ↑(P e).sites)) = w) :
    (∑ e, (log ((Sum.elim P (triplePorts R s n idx) e).m : ℝ) / log 2) *
      δ (x '' ↑(Sum.elim P (triplePorts R s n idx) e).sites)) =
      w + 3 * probeWeight s n cartesianLength := by
  rw [Fintype.sum_sum_type, ← hw, ← triple_wire_sum s n cartesianLength
    (fun p _ => by simp [cartesianLength])]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · rfl
  apply Finset.sum_congr
  · exact probeUnivEq _ _
  intro j _
  have hlog : log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [Sum.elim_inr, triplePorts, Nat.cast_ofNat, div_self hlog, one_mul,
    Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    hx, δ_pair]
  have h (p q : ℝ × ℝ) : cartesianLength q p = cartesianLength p q := by
    unfold cartesianLength
    congr 1
    ring
  rw [h j.2.2.val.1.val j.2.2.val.2.val]
  ring

theorem probeTripleWeight (P : J → FixedPorts r 0) (x : Fin r → ℝ × ℝ)
    (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (hx : ∀ p, x (idx p) = p.val)
    (hne : ∀ e, (P e).sites.Nonempty)
    (hw : w = ∑ e, (log ((P e).m : ℝ) / log 2) *
      ∫ d, (P e).sites.sup' (hne e) (fun j => g d (x j)) ∂μ)
    (pair : ∀ p q : ↥s, p ≠ q →
      (∫ d, max (g d p.val) (g d q.val) ∂μ) = cartesianLength p.val q.val)
    (hall : ∀ e, (Sum.elim P (triplePorts 0 s n idx) e).sites.Nonempty) :
    w + 3 * probeWeight s n cartesianLength =
      ∑ e, (log ((Sum.elim P (triplePorts 0 s n idx) e).m : ℝ) / log 2) *
        ∫ d, (Sum.elim P (triplePorts 0 s n idx) e).sites.sup' (hall e)
          (fun j => g d (x j)) ∂μ := by
  rw [Fintype.sum_sum_type, hw, ← triple_wire_sum s n cartesianLength
    (fun p _ => by simp [cartesianLength])]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · rfl
  apply Finset.sum_congr
  · exact probeUnivEq _ _
  intro j _
  have hlog : log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [← pair _ _ j.2.2.property]
  simp only [Sum.elim_inr, triplePorts, Nat.cast_ofNat, div_self hlog, one_mul]
  apply integral_congr_ae
  filter_upwards with d
  rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, hx, hx]

end
end Q484.Tensor
