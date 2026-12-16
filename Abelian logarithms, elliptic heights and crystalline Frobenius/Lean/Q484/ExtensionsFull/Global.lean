import Q484.HeightGrid.ArchMass
import Q484.Tensor.Joint

namespace Q484.ExtensionsFull

set_option maxHeartbeats 2000000

open MvPolynomial Q484.HeightGrid Q484.Criterion

noncomputable section
variable {T J X W F : Type} [Field F]

/-- Form the full letter before taking coefficient norms, so that cancellations
between a weighted extension and the correction survive the estimate. -/
def stationPoly (op : T → J → Matrix X X (MvPolynomial W F))
    (w : T → J → F) (c : T → Matrix X X F) (S : Finset J) (t : T) :
    Matrix X X (MvPolynomial W F) :=
  (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) + (c t).map C

variable [CharZero F] [Fintype (F →ₐ[ℚ] ℂ)] [Fintype T] [Fintype X]

def stationMass (P : T → Matrix X X (MvPolynomial W F)) : ℝ :=
  globalMass (Finset.univ : Finset ((F →ₐ[ℚ] ℂ) × T × X × X))
    (fun z => nodeMass z.1 1 (P z.2.1 z.2.2.1 z.2.2.2))

theorem stationMass_le [Fintype W] (P : T → Matrix X X (MvPolynomial W F))
    (d : ℕ) (hd : ∀ t i j, (P t i j).totalDegree ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (hcoeff : ∀ (σ : F →ₐ[ℚ] ℂ) t i j, ∀ e ∈ (P t i j).support,
      ‖σ ((P t i j).coeff e)‖ ≤ B) :
    stationMass P ≤ ((d : ℝ) + 1)^Fintype.card W * B := by
  classical
  unfold stationMass globalMass
  apply Finset.max'_le
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · positivity
  obtain ⟨⟨σ,t,i,j⟩, _, rfl⟩ := Finset.mem_image.mp ha
  have hc : ((P t i j).support.card : ℝ) ≤ ((d : ℝ) + 1)^Fintype.card W := by
    exact_mod_cast Q484.Tensor.joint_support_card (P t i j) (hd t i j)
  have hm := nodeMass_le σ 1 le_rfl (P t i j) (hd t i j) (hcoeff σ t i j)
  simp only [Nat.cast_one, one_pow, mul_one] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hc hB)

theorem station_grid_bound (P : T → Matrix X X (MvPolynomial W F))
    (d L : ℕ) (hL : 1 ≤ L) (hd : ∀ t i j, (P t i j).totalDegree ≤ d)
    (σ : F →ₐ[ℚ] ℂ) (x : W → Fin L) (t : T) (i j : X) :
    ‖σ (eval (fun k => gridNode F (x k)) (P t i j))‖ ≤ stationMass P * (L : ℝ)^d := by
  refine (nodeMass_bound σ L (P t i j) x).trans ((nodeMass_scale σ L hL _
    (hd t i j)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  unfold stationMass
  have h := globalMass_le_max
    (fun z : (F →ₐ[ℚ] ℂ) × T × X × X => nodeMass z.1 1 (P z.2.1 z.2.2.1 z.2.2.2))
    (Finset.mem_univ (σ,t,i,j))
  exact h

/-- Section 3.6. The full operator input of polynomial_register_model, uniform
in the receiving embedding and in the integer interpolation node. -/
theorem station_global_ha (op : T → J → Matrix X X (MvPolynomial W F))
    (w : T → J → F) (c : T → Matrix X X F) (S : Finset J)
    (d L : ℕ) (hL : 1 ≤ L) (δ R : ℝ)
    (hR : stationMass (stationPoly op w c S) * (L : ℝ)^d + δ ≤ R)
    (hd : ∀ t i j, (stationPoly op w c S t i j).totalDegree ≤ d)
    (σ : F →ₐ[ℚ] ℂ) (x : W → Fin L) :
    ∀ t i j, ‖(((∑ l ∈ S, (C (w t l) : MvPolynomial W F) • op t l) +
      (c t).map C).map (eval (fun k => gridNode F (x k)))).map σ.toRingHom i j‖ + δ ≤ R := by
  intro t i j
  exact (add_le_add (station_grid_bound (stationPoly op w c S) d L hL hd σ x t i j)
    (le_refl δ)).trans hR

end
end Q484.ExtensionsFull
