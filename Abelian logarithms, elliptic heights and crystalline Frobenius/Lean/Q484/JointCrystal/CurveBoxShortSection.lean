import Q484.JointCrystal.CurveBoxShortFactor
import Q484.JointCrystal.CurveBoxShortPoint
import Q484.JointCrystal.CurveBoxHTrivial
import Q484.JointCrystal.CurveBoxFibre

namespace Q484.JointCrystal
open Q484.Height Q484.HeightGrid PowerSeries
set_option maxHeartbeats 3000000

theorem curveBoxShortSection {I J E A K : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [AddCommGroup A] [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (ι : (J → Additive Kˣ) →+ E) (p : E →+ (I → A))
    (hex : ∀ y, p y = 0 ↔ ∃ z, ι z = y) (hp : Function.Surjective p)
    (coord : I → E → J → K) (active : J → I)
    (D : CurveBoxShort K (killedBy N A)) (t : J → K) (r : ℝ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (ht₀ : ∀ j, t j ≠ 0) (ht : ∀ j, 2*(D.B/r/r)*‖t j‖ < 1)
    (hn : ∀ i (x : killedBy N A), x ≠ 0 → ∀ y, p y = Pi.single i x.val →
      ∀ j, coord i y j ≠ 0)
    (he : ∀ i (x : killedBy N A), x ≠ 0 → ∀ y, p y = Pi.single i x.val →
      ∀ a j, coord i (y + ι a) j = coord i y j * ((a j).toMul : K))
    (law : ∀ i (x y : killedBy N A), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∀ u v : E, p u = Pi.single i x.val → p v = Pi.single i y.val → ∀ j,
      coord i (u + v) j = coord i u j * coord i v j *
        (if active j = i then D.multiplier (t j) x y else 1)) :
    ∃ s : I → killedBy N A →+ E,
      (∀ i x, p (s i x) = Pi.single i x.val) ∧
      (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j =
        if active j = i then (D.series (t j) r hr hr₁ hfac (ht j)).value x else 1) ∧
      ∀ y, torsionProjection N p (curveBoxSectionSum N s y) = y := by
  let F := fun (i : I) (j : J) => if active j = i then D.series (t j) r hr hr₁ hfac (ht j)
    else curveBoxHTrivial K (killedBy N A)
  have hB := zero_le_one.trans D.hB
  have le : D.B ≤ D.B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB hr₁)
  have le' : D.B/r ≤ D.B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
  have small (j : J) : D.B * ‖t j‖ < 1 :=
    (mul_le_mul_of_nonneg_right ((le.trans le').trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2))) (norm_nonneg _)).trans_lt (ht j)
  have mult (i : I) (x y : killedBy N A) (hop : x ≠ -y) (j : J) :
      (F i j).factor x y = if active j = i then D.multiplier (t j) x y else 1 := by
    by_cases e : active j = i
    · obtain ⟨hq,hR,hx⟩ := D.shortPoint (ht₀ j) (small j)
      have hz : x+y ≠ 0 := fun h => hop (eq_neg_of_add_eq_zero_left h)
      simp only [F,if_pos e]
      exact D.series_factor _ _ hr hr₁ hfac (ht j) hq hR x y hz (hx _ hz)
    · simp [F,e]
  obtain ⟨s,ps,cs,ss⟩ := curveBoxHSection N hN β p coord F
    (fun i x h => curveBoxFibre ι p hex _ (hp _) (coord i) (hn i x h) (he i x h))
    (fun i x y h k ne op u v a b j => by rw [mult i x y op j]; exact law i x y h k ne op u v a b j)
  refine ⟨s,ps,?_,ss⟩
  intro i x hx j
  rw [cs i x hx j]
  by_cases h : active j = i <;> simp [F,h]

end Q484.JointCrystal
