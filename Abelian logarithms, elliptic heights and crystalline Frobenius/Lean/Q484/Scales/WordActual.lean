import Q484.Scales.WordBudget
import Q484.Scales.WordScale
import Q484.Scales.WordOp
import Q484.Quant.DiscEmbedding
import Q484.Tensor.SliceStream

namespace Q484.Scales
open Filter Q484.Smooth Q484.Tensor Q484.Quant
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem PaperScale.word_actual {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a c C E β η : ℝ} (ha : 0 < a) (d f : ℕ) (h0 : 0 ≤ C) (hc : c < C)
    (hE : C ≤ E) (hb : C < β-1) (he : E < η) (hb' : β-1 ≤ η) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let x := P*R^C
      let y := P*R^E
      let z := P*R^η
      ∀ {F : Type} [Field F] [NumberField F] {H m₀ N s₀ : ℕ}
        (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
        {dim core M T w r deg : ℕ} {coeffMass disc W B α bound : ℝ} (bits : ℕ),
        Module.finrank ℚ F ≤ m i^f → Fintype.card (sliceData H m₀ N s₀) ≤ 2^U →
        m₀*s₀+1 ≤ U → dim ≤ 2^U → core ≤ 2^(2*U) → w ≤ 2^U → r ≤ 2^U →
        (M:ℝ) ≤ x → (T:ℝ) ≤ x → disc ≤ x →
        (deg:ℝ) ≤ P*R^c → 0 ≤ coeffMass → coeffMass ≤ (2:ℝ)^(P*R^c) →
        0 ≤ W → W ≤ 2^y → 0 ≤ B → B ≤ 2^y →
        0 ≤ α → α ≤ (2:ℝ)^(-3*z) → 0 ≤ bound → bound ≤ (2:ℝ)^((m i:ℝ)^10) →
        let n := m₀*s₀
        let size : ℕ := t * ((0+1)*((n+2)*deg)) + 1
        let op := coeffMass * (max 1 (size:ℝ))^deg
        let err := (2:ℝ)^(-z)
        let scaleBound := 3 * (2:ℝ)^disc
        let part := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
          (r:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits)
        let cap := scaleBound * ((dim:ℝ)^(n+1) * (2^M + 2 / (2:ℝ)^bits)^2 * part^n)
        let shift := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((d:ℝ) * ((dim:ℝ) * W)^d * α))
        let ampl := part + shift + scaleBound * (2^M + 2 / (2:ℝ)^bits) + (2^M + 2 / (2:ℝ)^bits)
        let coreBound := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((core:ℝ) * B)^d)
        let paths := Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t))
        ((Finset.univ.filter (fun τ => ¬good τ)).card:ℝ) * (paths*cap^t) ≤ (2:ℝ)^(P*R^(β-1)) ∧
        ((Finset.univ.filter good).card:ℝ) * (paths*((t:ℝ)*err*(cap+1)^t)) ≤
          (2:ℝ)^(-z + 2*P*R^(β-1)) ∧
        ((dim:ℝ)*bound+1)^2*ampl+coreBound ≤ (2:ℝ)^((m i:ℝ)^11) ∧
        (dim:ℝ)*ampl*((dim:ℝ)^n*((n+1:ℕ):ℝ)*ampl^n)*shift ≤ err := by
  filter_upwards [h.word_scale k d ha h0 hE hb he hb', h.word_op hk a hc,
    h.physical_limit hk, h.m_top.eventually (grid_size hk f),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop d)]
    with i sc ops lim grid hd₀ hr₀ hd
  intro U t P R x y z F _ _ H m₀ N s₀ good _ dim core M T w r deg coeffMass disc W B α bound bits
    hf hslice hn hdim hcore hw hr hM hT hg hdeg hmass hmass' hW hW' hB hB' hα hα' hbound hbound'
    n size op err scaleBound part cap shift ampl coreBound paths
  obtain ⟨hm,hx,hxs,hy,hz,hdz,hcz,hcost⟩ := sc
  obtain ⟨hu,hum,_⟩ := lim
  change 1024 ≤ U at hu
  change U^500 ≤ m i at hum
  have hp₀ : 0 ≤ P := by unfold P precision; positivity
  have hmx : (m i:ℝ) ≤ x :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (show (1:ℝ) ≤ D i by exact_mod_cast hd₀)
        (by positivity : 0 ≤ 2*a))).trans
      (le_mul_of_one_le_right hp₀
        (Real.one_le_rpow (show 1 ≤ R from hr₀) h0))
  have hu' : 1 < U := by omega
  have hm₁ : U ≤ m i := (Nat.le_self_pow (by decide : 500 ≠ 0) U).trans hum
  have hux : (U:ℝ) ≤ x := (Nat.cast_le.mpr hm₁).trans hmx
  have castBound : ∀ {j e : ℕ}, j ≤ 2^e → e ≤ m i → (j:ℝ) ≤ (2:ℝ)^x := by
    intro j e hj he'
    refine (show (j:ℝ) ≤ (2:ℝ)^e by exact_mod_cast hj).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Nat.cast_le.mpr he').trans hmx)
  have small : ∀ {j : ℕ}, j ≤ m i → (j:ℝ) ≤ (2:ℝ)^x :=
    fun hj => castBound (hj.trans (Nat.lt_two_pow_self (n := m i)).le) le_rfl
  have hc₂ : 2*U ≤ m i :=
    (show 2*U ≤ U^2 by nlinarith).trans
      ((Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 2 ≤ 500)).trans hum)
  have hp : (Fintype.card (SlicePaths H m₀ N s₀ t):ℝ) ≤ (2:ℝ)^x := by
    rw [Fintype.card_congr (sliceStreams H m₀ N s₀ t)]
    have he' : 3*(m₀*s₀)+2*U ≤ U^2 := by nlinarith
    have hs := disc_stream_size (t := t) (bits := m₀*s₀) (W := ((U^2:ℕ):ℝ))
      hslice (by exact_mod_cast he')
    have hs' := (Real.sqrt_le_iff.mp hs).2
    refine hs'.trans ?_
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Nat.cast_mul, ← Nat.cast_add]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine le_trans (Nat.cast_le.mpr ?_) hmx
    unfold t
    rw [← pow_add, ← two_mul]
    exact (Nat.mul_le_mul_right _ (show 2 ≤ U by omega)).trans
      ((pow_succ' U 102).symm.le.trans ((Nat.pow_le_pow_right hu'.le (by decide : 103 ≤ 500)).trans hum))
  have ha₀ := disc_embedding_card F good
  have hfe := hf.trans grid
  have ha₁ := castBound ((Nat.le_add_left _ _).trans (ha₀.le.trans hfe)) hm₁
  have hb₁ := castBound ((Nat.le_add_right _ _).trans (ha₀.le.trans hfe)) hm₁
  have hcost' : 40*x*((n+1:ℕ):ℝ)*((t+1:ℕ):ℝ) ≤ P*R^(β-1) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
      (show 0 ≤ 40*x by have : 4 ≤ x := hx; linarith)) (Nat.cast_nonneg _)) hcost
  have htop : t ≤ m i := (Nat.pow_le_pow_right hu'.le (by decide : 100 ≤ 500)).trans hum
  have hop : 0 ≤ op := by unfold op; positivity
  rw [mul_assoc (2:ℝ) P]
  exact word_budget bits hm hx hxs hy hz hdz hcz hcost' hop hW hB hα hbound
    (castBound hdim hm₁) (castBound hcore hc₂) (small (hn.trans hm₁)) (small htop)
    hM hux hT (castBound hw hm₁) (castBound hr hm₁) (small (hd.trans hm₁))
    ha₁ hb₁ hp (ops hn hdeg hmass') hg hW' hB' hα' hbound'

end Q484.Scales


