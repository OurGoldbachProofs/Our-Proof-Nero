import Q484.TraceNext.BasisFinal
import Q484.TraceNext.ThetaBlocks

namespace Q484.TraceNext
open Q484.Upper Q484.TraceFull Q484.Smooth Q484.Compression Q484.Corners Q484.Scales Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem liftBasisSimplex {j l d : ℕ} {B : ℝ} (h : j ≤ l) (hb : 0 ≤ B) :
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

theorem liftBasis {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    (k d e : ℕ) (hdim : 0 < d) {c z : ℝ} (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hz : 10*c ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let N := m ^ k
    let b₁ := (m:ℝ)^e
    ∀ {G σ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype σ] [DecidableEq σ]
      [NeZero N] (full : Finset σ) (J : ℕ)
      (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
      (M₀ D' : Fin k → Matrix (Fin d) (Fin d) ℂ)
      (hDM : ∀ t, D' t * M₀ t = 1)
      (hM : ∀ t j l, ‖M₀ t j l‖ ≤ b₁) (hD : ∀ t j l, ‖D' t j l‖ ≤ b₁)
      (qG : Fin k × β → G → Fin d → ZMod N)
      (χ : Fin k × β → G → G →* ℂˣ) (hχ : ∀ t, Function.Injective (χ t))
      (Q : ℝ), (m:ℝ) ≤ Q →
      let T₁ := RetainedBox full m J
      let Y₁ := Subtype P₀
      let U := globalBlocksC Y₁ (multiJointC T₁ (fun r : Fin k × β =>
        simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)))
      let V₀ := globalBlocksD Y₁ (multiJointD T₁ (fun r : Fin k × β =>
        simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)))
      (∀ i j, ‖U i j‖ ≤ (2:ℝ)^(Q*R^z)) ∧ (∀ i j, ‖V₀ i j‖ ≤ (2:ℝ)^(Q*R^z)) := by
  have scale := floor_scale hm hd hr hl
  filter_upwards [nodeVaryHeight scale k d k e c hc,
    hm.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i ht hm1 hR
  intro m R β J₀ N b₁ G σ _ _ _ _ _ _ full J P₀ _ _ M₀ D' hDM hM hD qG χ hχ Q hQ
    T₁ Y₁ U V₀
  let H₁ := R^c
  change 2 ≤ R at hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hb₁ : 1 ≤ b₁ := one_le_pow₀ hm'
  have hb₀ : 0 ≤ b₁ := zero_le_one.trans hb₁
  have hH₁ : 0 ≤ H₁ := Real.rpow_nonneg hR0 _
  have hJ₀ : 0 < J₀ := by
    have hmpos : 0 < m := hm1
    have hpos := smoothR_pos m
    change 0 < jetOrder m
    unfold jetOrder
    positivity
  let L := m * ⌈R⌉₊^(k+65)
  have hJL : J₀ ≤ L := (paper_jet_orders m k hR1).2
  have hJL' : (J₀:ℝ) ≤ L := by exact_mod_cast hJL
  have hdim₁ : (1:ℝ) ≤ 2^((m:ℝ)*R^c) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨hr₁,_,_,hv,ha,_,_⟩ := ht (fun _ => 0) (fun _ => by simpa using hb₀)
    0 1 0 M₀ (by push_cast; exact mul_nonneg (Nat.cast_nonneg _) hH₁)
    (by simpa using hdim₁) zero_le_one hM
  have hr₀ : 1 + d * (b₁ * (N + (N:ℝ)*J₀)) ≤ Real.exp H₁ := by
    refine le_trans ?_ hr₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hJL' (Nat.cast_nonneg _))) hb₀) (Nat.cast_nonneg _))
  obtain ⟨_,_,hU,hV,_⟩ := thetaBlocks (RingHom.id ℂ) hdim full m J J₀
    (fun _ _ => 0) χ hχ 1 (one_pow N) (fun r => M₀ r.1) (fun r => D' r.1) qG
    (fun r => hDM r.1) hb₁ (fun r => hM r.1) (fun r => hD r.1) hH₁ hr₀
    0 (fun _ _ => rfl) P₀ hJ₀
  have hstep : (2:ℝ)^((m:ℝ)*R^(10*c)) ≤ (2:ℝ)^(Q*R^z) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul hQ (Real.rpow_le_rpow_of_exponent_le hR1 hz)
        (by positivity) ((Nat.cast_nonneg _).trans hQ))
  have hge : 1 ≤ globalProperEntryBound (Fin k) β d m 0 b₁ := by
    unfold globalProperEntryBound
    exact one_le_pow₀ (le_max_left _ _)
  rw [Nat.cast_one, one_mul] at hv ha
  constructor
  · intro i j
    refine (hU i j).trans (le_trans ?_ (hv.trans hstep))
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJL' hH₁)) _).trans
      (le_mul_of_one_le_right (by positivity) hge)
  · intro i j
    have hsl : 0 ≤ simplexLoss d J₀ b₁ := by unfold simplexLoss; positivity
    have hsl' : 0 ≤ simplexLoss d L b₁ := by unfold simplexLoss; positivity
    refine (hV i j).trans (le_trans ?_ (ha.trans hstep))
    exact (pow_le_pow_left₀ hsl (liftBasisSimplex hJL hb₀) _).trans
      (le_mul_of_one_le_left (pow_nonneg hsl' _) hge)

end Q484.TraceNext
