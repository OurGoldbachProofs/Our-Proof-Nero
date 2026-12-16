import Q484.Quant.DiscNodeCoeff
namespace Q484.Quant
open Q484.Scales Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter MvPolynomial
open Q484.Criterion Q484.Spectral Q484.Smooth
open scoped Classical


set_option maxHeartbeats 1000000 in
private theorem precision_height_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a)
    (k e r : ℕ) (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop, ∀ t d : ℕ, ∀ Hc Hp b J : ℝ,
      0 < t → (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ precision ((a + α) / 2) (m i) (D i) * smoothR (m i)^C →
      Hp ≤ smoothR (m i)^c → max 0 C + 2 ≤ b →
      J ≤ Hc + Hp * d + Real.log (((d : ℝ) + 1)^r) →
      ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m i : ℝ) +
        upperQ ((a + α)/2) (m i) (D i) + t * (J / Real.log 2) ≤
          precision ((a + α) / 2) (m i) (D i) * smoothR (m i) ^ (b - 1) := by
  have ha : 0 < (a + α)/2 := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [disc_budget h hl ha k e (C + c + 1),
    disc_height_size h r C hc,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (h.U_R l 100 zero_lt_one).def (half_pos h2)] with i hu hs hR hU
  intro t d Hc Hp b J ht ht' hd' hC hP hb hcost
  let P := precision ((a + α)/2) (m i) (D i)
  let R := smoothR (m i)
  have hp0 : 0 ≤ P := by unfold P precision; positivity
  have hr2 : 2 ≤ R := hR
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := smoothR_pos _
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have haux : 1 ≤ (auxU l (m i) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => by
      rw [hz, Nat.cast_zero, zero_pow (by decide : 100 ≠ 0)] at ht'
      linarith)
  have hsmall := hs d 0 Hp hd' (by exact (Nat.cast_nonneg d).trans hd') hP
  have hbase := hu t 1 _ ht' (by rw [Nat.cast_one]; linarith) hsmall
  rw [Nat.cast_one, one_mul, zero_add] at hbase
  have htR : (t : ℝ) ≤ Real.log 2 / 2 * R := by
    refine ht'.trans ?_
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hU
    exact hU
  have hterm : (t : ℝ) * (Hc / Real.log 2) ≤ P * R ^ (max 0 C + 1) / 2 := by
    calc
      _ ≤ Real.log 2 / 2 * R * (P * R ^ (max 0 C) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hC.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
            (le_max_right _ _)) hp0)) h2.le) (Nat.cast_nonneg _) |>.trans
            (mul_le_mul_of_nonneg_right htR (by positivity))
      _ = _ := by rw [Real.rpow_add hr0, Real.rpow_one]; field_simp
  have hhalf : P ≤ P * R ^ (max 0 C + 1) / 2 := by
    have hh : 2 ≤ R ^ (max 0 C + 1) := hr2.trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hr1 (show (1:ℝ) ≤ max 0 C + 1 by linarith [le_max_left (0:ℝ) C]))
    linarith [mul_le_mul_of_nonneg_left hh hp0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (show max 0 C + 1 ≤ b - 1 by linarith)) hp0)
  have hnorm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcost h2.le)
    (Nat.cast_nonneg (α := ℝ) t)
  dsimp only [P, R] at hterm hhalf ⊢
  simp only [add_div, mul_add] at hnorm hbase hterm hhalf ⊢
  linarith only [hnorm,hbase,hterm,hhalf]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The sampled station uses the coefficient envelope only once, before
reindexing its entries and forming the tensor power. -/
theorem disc_precision_height_station {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a) (k e : ℕ) (B C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop,
      ∀ {F : Type} [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ)
        (term : Ideal (𝓞 F) → Matrix (sliceWords rows s × sliceEndpoint H rows N s)
          (sliceEndpoint H rows N s) (MvPolynomial V F))
        (grid : Ideal (𝓞 F) → V → Fin g → F) (d : ℕ) (Hc Hp : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ precision ((a + α) / 2) (m i) (D i) * smoothR (m i)^C → Hp ≤ smoothR (m i)^c →
      (∀ v ∈ places, ∀ x y, (term v x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun z => ∃ x y b, (term v x y).coeff b = z) Hc) →
      (∀ v ∈ places, ∀ n : V → Fin g,
        jointEnvelope (K := F) (fun z => ∃ x, grid v x (n x) = z) Hp) →
      ∀ radius b : ℝ, radius = smoothR (m i) → max 0 C + 2 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        ∀ ht : ∃ j, stationTensor t ((term v).map (eval (fun x => grid v x (n x)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t ((term v).map (eval (fun x => grid v x (n x))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [precision_height_budget h hl hα hαa k e (Fintype.card V) C hc,
    h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop B)] with i hu hm hD hB
  intro F _ _ hfield places t ht ht' H rows N s g term grid d Hc Hp hd' hC hP hd hcoeff hp
    radius b hr hb v hv n hn
  subst radius
  let point := fun x => grid v x (n x)
  let polys := fun w : (sliceWords rows s × sliceEndpoint H rows N s) ×
      sliceEndpoint H rows N s => term v w.1 w.2
  obtain ⟨G,hG,hcost,hclear⟩ := jointEnvelope.ideal
    (jetEnvelope polys point (fun z => ∃ w, eval point (polys w) = z)
      d Hc Hp (fun w => hd v hv w.1 w.2)
      (by simpa only [polys, Prod.exists] using hcoeff v hv) (hp v hv n) (fun _ h => h))
  refine (disc_shift_mono (disc_upperQ_mono (m := m i) hD hαa) (stationTensor t ((term v).map (eval point))) hn).trans ?_
  refine matrix_sample_disc_cost hm hB hfield (upperQ ((a + α)/2) (m i) (D i)) t ht
    (stationMatrix ((term v).map (eval point))) (stationTensor t ((term v).map (eval point))) (fun x j => (x.1 j, x.2 j))
    (fun _ => rfl) G hG ?_ ?_ hn
  · intro x y
    let w := sliceCoords H rows N s (x,y)
    exact hclear _ ⟨((w.1,w.2.1),w.2.2), rfl⟩
  · have heq : Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ) =
        normalizedLogNorm G / Real.log 2 := by
      rw [Real.logb, div_right_comm]; rfl
    rw [heq]
    exact hu t d Hc Hp b _ ht ht' hd' hC hP hb hcost


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem disc_precision_height_station_nat {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a) (k e exponent : ℕ) (B C : ℝ)
    :
    ∀ᶠ i in atTop,
      ∀ {F : Type} [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ), g ≤ m i ^ exponent →
      ∀ (term : Ideal (𝓞 F) → Matrix (sliceWords rows s × sliceEndpoint H rows N s)
          (sliceEndpoint H rows N s) (MvPolynomial V F))
        (d : ℕ) (Hc : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ precision ((a + α) / 2) (m i) (D i) * smoothR (m i)^C →
      (∀ v ∈ places, ∀ x y, (term v x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun z => ∃ x y b, (term v x y).coeff b = z) Hc) →
      ∀ radius b : ℝ, radius = smoothR (m i) → max 0 C + 2 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        ∀ ht : ∃ j, stationTensor t ((term v).map (eval (fun x => ((n x).val : F)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t ((term v).map (eval (fun x => ((n x).val : F))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_precision_height_station (V := V) h hl hα hαa k e B C (c := 1) zero_le_one,
    disc_node_height h exponent (c := 1) one_pos] with i hi hg
  intro F _ _ hf places t ht htu H rows N s g hsize term d Hc hd hC hdeg hcoeff
  exact hi hf places t ht htu H rows N s g term (fun _ _ j => (j.val : F)) d Hc _
    hd hC le_rfl hdeg hcoeff (fun _ _ n => hg hsize n)


variable {V : Type} [Fintype V]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem disc_precision_height_slice_nat {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a)
    (k e exponent : ℕ) (B C : ℝ) :
    ∀ᶠ i in atTop,
      ∀ {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ), g ≤ m i ^ exponent →
      ∀ (ops : Ideal (𝓞 F) → Fin (rows*s) × Bool → Matrix I I (MvPolynomial V F))
        (out : Matrix (sliceEndpoint H rows N s) I F)
        (input : Matrix I (sliceEndpoint H rows N s) F) (d : ℕ) (Hc : ℝ),
      (((rows*s+2)*d : ℕ) : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      (Hc + Real.log (((Fintype.card I : ℝ)+1) * ((d : ℝ)+1)^Fintype.card V)) *
        ((rows*s+2 : ℕ) : ℝ) ≤ precision ((a + α) / 2) (m i) (D i) * smoothR (m i)^C →
      (∀ v ∈ places, ∀ z x y, (ops v z x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun x =>
        (∃ z i j r, (ops v z i j).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (out i j) : MvPolynomial V F).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (input i j) : MvPolynomial V F).coeff r = x)) Hc) →
      ∀ radius b : ℝ, radius = smoothR (m i) → max 0 C + 2 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        let term := sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
        ∀ ht : ∃ j, stationTensor t (term.map (eval (fun x => ((n x).val : F)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t (term.map (eval (fun x => ((n x).val : F))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_precision_height_station_nat (V := V) h hl hα hαa k e exponent B C] with i hi
  intro F I _ _ _ _ hf places t ht htu H rows N s g hsize ops out input d Hc hd hC hdeg hcoeff
  exact hi hf places t ht htu H rows N s g hsize
    (fun v => sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C))
    ((rows*s+2)*d) _ hd hC
    (fun v hv => sliceMatrix_degree_const (ops v) word out input
      (fun w => (word_length w).le) (hdeg v hv))
    (fun v hv => disc_slice_envelope (ops v) (out.map MvPolynomial.C)
      (input.map MvPolynomial.C) (hdeg v hv) (by simp) (hcoeff v hv))

end Q484.Quant
