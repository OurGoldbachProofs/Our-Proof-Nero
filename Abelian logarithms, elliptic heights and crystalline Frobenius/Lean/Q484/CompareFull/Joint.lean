import Q484.OnePlaceFull.Letters
import Q484.Tensor.EnvelopeSampleCost
import Q484.CompareFull.HeightScale
import Q484.Smooth.WaveTransfer

namespace Q484.CompareFull
open Q484.OnePlaceFull Q484.Smooth Q484.Tensor Q484.Scales Filter
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem jointArch (n L x w : ℕ) (h : ℝ)
    (hh : 0 ≤ h) (hx : (x:ℝ)+1 ≤ (2:ℝ)^h) (hw : (w:ℝ)+1 ≤ (2:ℝ)^h) :
    let H := (2:ℝ)^h
    let W := (w:ℝ) * (H * (((x:ℝ)+1)^L * H^L)) + H
    Real.logb 2 (max 1 ((x:ℝ)^(n+1)*W^2*W^n)) ≤ h*((3*(L+1)*(n+2):ℕ):ℝ) := by
  intro H W
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) hh
  have hx' : (x:ℝ) ≤ H := by linarith
  have hW : W ≤ H^(2*L+2) := by
    calc
      W ≤ (w:ℝ) * (H * (H^L * H^L)) + H := by unfold W; gcongr
      _ ≤ ((w:ℝ)+1) * (H * (H^L * H^L)) := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
          ((one_le_pow₀ hH).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH))))
      _ ≤ H * (H * (H^L * H^L)) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by rw [two_mul, pow_add, pow_add]; ring
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  refine max_le (one_le_pow₀ hH) ?_
  calc
    _ ≤ H^(n+1)*(H^(2*L+2))^2*(H^(2*L+2))^n := by gcongr
    _ ≤ H^(3*(L+1)*(n+2)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hH (by nlinarith)

variable {F X J Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X] {n : ℕ}

theorem jointLetters (letters : Ξ → Matrix X X F) (indices : Finset ℕ)
    (coeff : Fin n × Bool → ℕ → F) (digits : Fin n × Bool → ℕ → List Ξ)
    (corr : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (L bits : ℕ) (D : Ideal (𝓞 F)) {h budget : ℝ}
    (hD : D ≠ ⊥) (hcost : normalizedLogNorm D ≤ h * Real.log 2)
    (hb : (bits:ℝ) ≤ h) (hx : (Fintype.card X:ℝ)+1 ≤ (2:ℝ)^h)
    (hw : (indices.card:ℝ)+1 ≤ (2:ℝ)^h)
    (dl : ∀ l i j, IdealClears D (letters l i j))
    (dw : ∀ t j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (coeff t j))
    (dc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i j))
    (do' : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (di : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (bl : ∀ (σ : F →ₐ[ℚ] ℂ) l i j, ‖σ (letters l i j)‖ ≤ (2:ℝ)^h)
    (bw : ∀ t j (τ : F →+* ℂ), ‖τ (coeff t j)‖ ≤ (2:ℝ)^h)
    (bc : ∀ t (τ : F →+* ℂ) i j, ‖τ (corr t i j)‖ ≤ (2:ℝ)^h)
    (bo : ∀ (τ : F →+* ℂ) i j, ‖τ (out i j)‖ ≤ (2:ℝ)^h)
    (bi : ∀ (τ : F →+* ℂ) i j, ‖τ (input i j)‖ ≤ (2:ℝ)^h)
    (hbudget : 6*((L:ℝ)+1)*((n:ℝ)+2)*h ≤ budget) :
    JointLetters letters indices coeff digits corr out input L budget := by
  let E := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
  have he : E ≠ ⊥ := natCast_span_ne_bot (by positivity : 0 < (2:ℕ)^bits)
  have hsub : E^2*D ≤ E := Ideal.mul_le_left.trans (by rw [pow_two]; exact Ideal.mul_le_left)
  have hh := (Nat.cast_nonneg (α := ℝ) bits).trans hb
  refine ⟨E^2*D, (2:ℝ)^h, mul_ne_zero (pow_ne_zero _ he) hD,
    Real.one_le_rpow (by norm_num) hh, fun l i j => (dl l i j).restrict Ideal.mul_le_right,
    fun t j _ => (dw t j).restrict hsub, fun t i j => (dc t i j).restrict Ideal.mul_le_left,
    fun i j => (do' i j).restrict hsub, fun i j => (di i j).restrict hsub, bl,
    fun σ t j _ => bw t j σ.toRingHom, fun σ t => bc t σ.toRingHom,
    fun σ => bo σ.toRingHom, fun σ => bi σ.toRingHom, ?_⟩
  have cost := envelopeSampleCost D hD bits ((L+1)*(n+2)) _ hcost
  rw [Real.logb, div_right_comm, mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at cost
  rw [← pow_mul]
  refine (add_le_add cost (jointArch n L _ _ h hh hx hw)).trans (le_trans ?_ hbudget)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ((L:ℝ)+1)*((n:ℝ)+2) by positivity)]

theorem jointBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ {L n : ℕ} {A b h : ℝ},
      L ≤ auxU k (seq i) → n ≤ auxU k (seq i) → 0 ≤ A →
      h ≤ A * (smoothR (seq i))^b →
      6*((L:ℝ)+1)*((n:ℝ)+2)*h ≤ A * (smoothR (seq i))^(b+1) := by
  filter_upwards [scale.grid_scales hk] with i hg
  intro L n A b h hl hn ha hh
  obtain ⟨hu,_,hr,_,_,_,hup⟩ := hg
  rw [gridY_cube] at hr hup
  let U := auxU k (seq i)
  let R := smoothR (seq i)
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hu' : 1024 ≤ (U:ℝ) := by exact_mod_cast hu
  have hl' : (L:ℝ)+1 ≤ 2*(U:ℝ) := by exact_mod_cast (show L+1 ≤ 2*U by unfold U; omega)
  have hn' : (n:ℝ)+2 ≤ 3*(U:ℝ) := by exact_mod_cast (show n+2 ≤ 3*U by unfold U; omega)
  have hprod : 6*((L:ℝ)+1)*((n:ℝ)+2) ≤ R := by
    calc
      _ ≤ 6*(2*(U:ℝ))*(3*(U:ℝ)) := by gcongr
      _ = 36*(U:ℝ)^2 := by ring
      _ ≤ (U:ℝ)*(U:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ R := by
        rw [← pow_succ']
        exact (pow_le_pow_right₀ (by linarith : 1 ≤ (U:ℝ)) (by decide : 3 ≤ 1203)).trans hup
  calc
    _ ≤ 6*((L:ℝ)+1)*((n:ℝ)+2)*(A*R^b) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ R*(A*R^b) := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = A*R^(b+1) := by rw [Real.rpow_add hR, Real.rpow_one]; ring

theorem jointCards {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (K : ℕ) {z : ℝ} (hz : 41 ≤ z) :
    ∀ᶠ i in atTop,
      let m := seq i
      let U := auxU k m
      let R := smoothR m
      ∀ {n : ℕ}, n ≤ 2^(U/2) → K*(3*2^K) ≤ U ∧
        (n:ℝ)+1 ≤ (2:ℝ)^((m:ℝ)*R^z) ∧
        ((waveIndices (gridY m)).card:ℝ)+1 ≤ (2:ℝ)^((m:ℝ)*R^z) := by
  filter_upwards [scale.grid_scales hk, scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop (K*(3*2^K)))]
    with i hg hm hK
  intro m U R n hn
  obtain ⟨hu,hx,hr,hw,_,_,hup⟩ := hg
  have hw' : ((waveIndices (gridY m)).card:ℝ) ≤ (2:ℝ)^U := by
    simp only [waveIndices, Finset.card_range]
    push_cast
    have hf := Nat.floor_le (show 0 ≤ gridY m ^ 3 / 2 by positivity)
    linarith only [hf,hr,hw]
  rw [gridY_cube] at hr hup
  have hu' : 1024 ≤ (U:ℝ) := by exact_mod_cast hu
  have hr' : 1 ≤ R := hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : ((U+1:ℕ):ℝ) ≤ (m:ℝ)*R^z := by
    calc
      _ ≤ (U:ℝ)^2 := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [hu', sq_nonneg ((U:ℝ)-1)]
      _ ≤ R := (pow_le_pow_right₀ (by linarith only [hu'] : 1 ≤ (U:ℝ)) (by decide : 2 ≤ 1203)).trans hup
      _ ≤ R^z := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr' (by linarith only [hz] : 1 ≤ z)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hr') _) hm'
  have hplus : (2:ℝ)^U+1 ≤ (2:ℝ)^((m:ℝ)*R^z) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    rw [Real.rpow_natCast, pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := U)]
  have hn' : (n:ℝ) ≤ (2:ℝ)^U := by
    exact_mod_cast hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self U 2))
  exact ⟨hK, (add_le_add hn' le_rfl).trans hplus, (add_le_add hw' le_rfl).trans hplus⟩

end Q484.CompareFull
