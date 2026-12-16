import Q484.Upper.NodeVaryHeight
import Q484.TraceFull.FloorScale
import Q484.TraceNext.DimensionPaper
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Upper Q484.TraceFull Q484.Smooth Q484.Compression Q484.Corners Q484.Scales Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem basisCard {T Y I G J : Type} [Fintype T] [Fintype Y] [Fintype I]
    [DecidableEq I] [Fintype G] [Fintype J] :
    Fintype.card (T × Y × (I → J × G)) =
    Fintype.card (Y × ((T × (I → G)) × (I → J))) := by
  simp only [Fintype.card_prod, Fintype.card_fun, mul_pow]
  ring

private theorem basisSimplex {j l d : ℕ} {B : ℝ} (h : j ≤ l) (hb : 0 ≤ B) :
    simplexLoss d j B ≤ simplexLoss d l B := by
  have h₁ : (j:ℝ) ≤ l := by exact_mod_cast h
  have h₂ : j-1 ≤ l-1 := Nat.sub_le_sub_right h 1
  unfold simplexLoss
  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
    (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (by positivity) (by linarith :
      (j:ℝ)+d+1+j ≤ (l:ℝ)+d+1+l) _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂)
  · exact pow_le_pow_right₀ (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hb]) h₂
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : (j:ℝ)+1 ≤ (l:ℝ)+1) _).trans
      (pow_le_pow_right₀ (by linarith) h)

theorem basisFinal {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    (k d e : ℕ) {c z : ℝ} (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hz : 10*c ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let N := m ^ k
    let b₁ := (m:ℝ)^e
    let H₁ := R^c
    let H := (2:ℝ)^H₁
    let v := (2:ℝ)^((m:ℝ)*(2*R)^z)
    ∀ (direction : (Fin k → Fin d) → ℂ), (∀ g, ‖direction g‖ ≤ b₁) →
    ∀ (J n : ℕ) (δ : ℝ) (M₀ D' : Fin k → Matrix (Fin d) (Fin d) ℂ),
      J ≤ J₀ → (n:ℝ) ≤ 2^((m:ℝ)*R^c) → δ ≤ 1 →
      (∀ t j l, ‖M₀ t j l‖ ≤ b₁) → (∀ t j l, ‖D' t j l‖ ≤ b₁) →
      1 ≤ b₁ ∧ 0 ≤ H₁ ∧ 1 ≤ H ∧ H ≤ 2^m ∧ H ≤ 2^((2*R)^z) ∧ 0 ≤ v ∧
      1 + d * (b₁ * (N + (N:ℝ)*J₀)) ≤ Real.exp H₁ ∧
      ((N:ℝ)*J₀)^Fintype.card (Fin k) ≤ (2:ℝ)^((2*R)^z) ∧
      (∀ g, ‖globalFullTransform M₀ direction g‖ + δ ≤ H) ∧
      (n:ℝ) * (Real.exp (J₀ * H₁) ^ Fintype.card (Fin k × β) *
        globalProperEntryBound (Fin k) β d m J b₁) ≤ v ∧
      (n:ℝ) * (globalProperEntryBound (Fin k) β d m J b₁ *
        simplexLoss d J₀ b₁ ^ Fintype.card (Fin k × β)) ≤ v ∧
      0 ≤ cornerEntryBound (Fin k) β (Fin d) m J ((N:ℝ)*J₀) H ∧
      cornerEntryBound (Fin k) β (Fin d) m J ((N:ℝ)*J₀) H ≤ v := by
  have scale := floor_scale hm hd hr hl
  filter_upwards [nodeVaryHeight scale k d k e c hc, scale.precision_square 0 c,
    hm.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i ht hs hm1 hR
  intro m R β J₀ N b₁ H₁ H v direction hdir J n δ M₀ D' hJ hn hδ hM hD
  change 2 ≤ R at hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans hc
  have hstep : R^(10*c) ≤ (2*R)^z :=
    (Real.rpow_le_rpow_of_exponent_le hR1 hz).trans
      (Real.rpow_le_rpow hR0 (by linarith) (by linarith))
  have hstep' : H₁ ≤ (2*R)^z :=
    (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : c ≤ 10*c)).trans hstep
  have hsmall : H₁ ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    simpa only [precision, mul_zero, Real.rpow_zero, mul_one, pow_two] using hs
  let L := m * ⌈R⌉₊^(k+65)
  have hJL : J₀ ≤ L := (paper_jet_orders m k hR1).2
  have hJL' : (J₀:ℝ) ≤ L := by exact_mod_cast hJL
  have hj : (J:ℝ) ≤ m*R^c := by
    refine (Nat.cast_le.mpr (hJ.trans hJL)).trans ?_
    have hceil : (⌈R⌉₊:ℝ) ≤ R^2 := by nlinarith [Nat.ceil_lt_add_one hR0]
    unfold L
    rw [Nat.cast_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil (k+65)).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hc
  obtain ⟨hr₁,hP,hfull,hv,ha,_,ub⟩ := ht direction hdir J n δ M₀ hj hn hδ hM
  have hv' : (2:ℝ)^((m:ℝ)*R^(10*c)) ≤ v :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
  have hb₁ : 1 ≤ b₁ := one_le_pow₀ hm'
  have hb₀ : 0 ≤ b₁ := zero_le_one.trans hb₁
  have hH₁ : 0 ≤ H₁ := Real.rpow_nonneg hR0 _
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) hH₁
  have hpos : 0 ≤ globalProperEntryBound (Fin k) β d m J b₁ := by
    unfold globalProperEntryBound
    exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨hb₁,hH₁,hH,?_,Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep',
    by unfold v; positivity,?_,?_,hfull,?_,?_,?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsmall
  · refine le_trans ?_ hr₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hJL' (Nat.cast_nonneg _))) hb₀) (Nat.cast_nonneg _))
  · refine le_trans ?_ (hP.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hJL' (Nat.cast_nonneg _)) _
  · refine le_trans ?_ (hv.trans hv')
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJL' hH₁)) _) hpos)
      (Nat.cast_nonneg _)
  · refine le_trans ?_ (ha.trans hv')
    have hsl : 0 ≤ simplexLoss d J₀ b₁ := by unfold simplexLoss; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsl (basisSimplex hJL hb₀) _) hpos) (Nat.cast_nonneg _)
  · unfold cornerEntryBound
    exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  · refine le_trans ?_ (ub.trans hv')
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)*J₀)
      (mul_le_mul_of_nonneg_left hJL' (Nat.cast_nonneg N)) (Fintype.card (Fin k))
    unfold cornerEntryBound
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (max_le_max hu (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (zero_le_one.trans hH))))
      (Nat.cast_nonneg _))

end Q484.TraceNext
