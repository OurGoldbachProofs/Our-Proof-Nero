import Q484.JointCrystal.CurveBoxShiftProduct
import Q484.JointCrystal.CurveBoxShiftFibre

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 3500000

variable {K A L V : Type} [NormedField K] [AddCommGroup A] [AddCommGroup L]
    [AddCommGroup V] {D : CurveBoxShort K V}

structure CurveBoxShiftData (D : CurveBoxShort K V) (A L : Type)
    [AddCommGroup A] [AddCommGroup L] where
  x : A → L → K
  y : A → L → K
  b : A → L → K
  m : A → A → L → L → K
  eqn : ∀ a, a ≠ 0 → ∀ z, y a z ^ 2 = 4*x a z ^ 3 - D.g₂*x a z - D.g₃
  bound : ∀ a, a ≠ 0 → ∀ z, ‖x a z‖ ≤ D.B ∧ ‖y a z‖ ≤ D.B ∧ ‖b a z‖ ≤ D.B
  chord : ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d → a ≠ -d → ∀ z w,
    x a z ≠ x d w ∧ y d w - y a z = 2*m a d z w*(x d w-x a z) ∧
    x (a+d) (z+w) = m a d z w ^ 2 - x a z - x d w ∧
    y (a+d) (z+w) = -y a z - 2*m a d z w*(x (a+d) (z+w)-x a z) ∧
    b (a+d) (z+w) = b a z + b d w - m a d z w

namespace CurveBoxShiftData
variable [CharZero K] (C₀ : CurveBoxShiftData D A L) {J : Type} (active : J → Prop)
    [DecidablePred active] (t : J → K)

def value (a : A) (z : L) (j : J) : K :=
  if active j then hValue (D.shiftH (C₀.x a z) (C₀.y a z) (C₀.b a z)) (t j) else 1

def factor (a d : A) (z w : L) (j : J) : K :=
  if active j then hValue (-(hParameter D.X₀ D.Y₀ * C (C₀.m a d z w) +
    D.shiftA (C₀.x (a+d) (z+w)) (C₀.y (a+d) (z+w)))) (t j) else 1

variable [CompleteSpace K] [IsUltrametricDist K]
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (ht : ∀ j, (D.B/r/r)*‖t j‖ < 1)

include hr hr₁ hfac ht in
theorem nonzero (a : A) (ha : a ≠ 0) (z : L) (j : J) :
    C₀.value active t a z j ≠ 0 := by
  unfold value
  split
  · exact (D.shiftValueData hr hr₁ hfac (ht j) (C₀.bound a ha z)).1
  · exact one_ne_zero

include hr hr₁ hfac ht in
theorem product (a d : A) (ha : a ≠ 0) (hd : d ≠ 0) (ne : a ≠ d) (op : a ≠ -d)
    (z w : L) (j : J) :
    C₀.value active t a z j * C₀.value active t d w j =
      C₀.factor active t a d z w j * C₀.value active t (a+d) (z+w) j := by
  obtain ⟨h,m,x,y,b⟩ := C₀.chord a d ha hd ne op z w
  have hs : a+d ≠ 0 := fun e => op (eq_neg_of_add_eq_zero_left e)
  by_cases act : active j
  · simp only [value,factor,if_pos act]
    exact (D.shiftValueProduct (C₀.eqn a ha z) (C₀.eqn d hd w) h m x y b hr hr₁ hfac (ht j)
      (C₀.bound a ha z) (C₀.bound d hd w) (C₀.bound (a+d) hs (z+w))).2.2.2
  · simp [value,factor,act]

end CurveBoxShiftData
end
end Q484.JointCrystal
