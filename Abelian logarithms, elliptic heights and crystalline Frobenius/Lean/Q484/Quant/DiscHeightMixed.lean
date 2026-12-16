import Q484.Quant.DiscHeightActual

namespace Q484.Quant
open Q484.Scales Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter MvPolynomial

theorem disc_shift_mono {F J : Type} [Field F] [NumberField F] [Fintype J]
    {q q' : ℕ} (h : q ≤ q') (T : J → F) (ht : ∃ j, T j ≠ 0) :
    discCost (shiftFraction q T ht) ≤ discCost (shiftFraction q' T ht) := by
  have hinc : shiftFraction q' T ht ≤ shiftFraction q T ht := by
    intro x hx
    change x ∈ shiftIdeal q' T at hx
    change x ∈ shiftIdeal q T
    rw [mem_shiftIdeal] at hx ⊢
    intro j
    obtain ⟨y, hy⟩ := hx j
    refine ⟨2 ^ (q' - q) * y, ?_⟩
    rw [hy, map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  have hpos : 0 < (FractionalIdeal.absNorm (shiftFraction q T ht) : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp (shiftFraction_ne q T ht)))
  unfold discCost
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos ?_)) (Nat.cast_nonneg _))
  exact_mod_cast fractional_absNorm_antitone (shiftFraction_ne q' T ht) hinc

theorem disc_upperQ_mono {m D : ℕ} (hd : 0 < D) {α a : ℝ} (ha : α ≤ a) :
    upperQ α m D ≤ upperQ ((a + α) / 2) m D := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ D from hd)) (by linarith)) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
/-- The shift follows the trace exponent α, while the height uses the
comparison exponent (a+α)/2 at the very same integer degree. -/
theorem disc_height_mixed {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a) (k e : ℕ) (B C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop,
      ∀ {F I J N W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
        [Fintype J],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (L : ↥places → List (Matrix I I (MvPolynomial V F)))
        (E : ↥places → Matrix I J (MvPolynomial V F))
        (point : ↥places → N → V → F)
        (T : Ideal (𝓞 F) → N → (Fin t → I) × (Fin t → J) → F)
        (P : ↥places → W → MvPolynomial V F) (d : ℕ) (Hc Hp : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ (m i : ℝ) * smoothR (m i)^C → Hp ≤ smoothR (m i)^c →
      (∀ v w, (P v w).totalDegree ≤ d) →
      (∀ v, jointEnvelope (K := F) (fun z => ∃ w b, (P v w).coeff b = z) Hc) →
      (∀ v n, jointEnvelope (K := F) (fun z => ∃ x, point v n x = z) Hp) →
      (∀ v, (((L v).length + 1 : ℕ) : ℝ) ≤ 5 * (auxU l (m i) : ℝ)) →
      (∀ v x y, ∃ w, P v w = E v x y) →
      (∀ v, ∀ A ∈ L v, ∀ x y, ∃ w, P v w = A x y) →
      ∀ (Kv : ↥places → Type) [∀ v, Field (Kv v)] (embed : ∀ v, F →+* Kv v)
        (layers : ∀ v, List (Matrix I I (MvPolynomial V (Kv v))))
        (terminal : ∀ v, Matrix I J (MvPolynomial V (Kv v)))
        (nodes : ∀ v, N → V → Kv v),
      (∀ v, layers v = (L v).map (fun A => A.map (MvPolynomial.map (embed v)))) →
      (∀ v, terminal v = (E v).map (MvPolynomial.map (embed v))) →
      (∀ v n, nodes v n = embed v ∘ point v n) →
      (∀ (v : ↥places) n j, embed v (T v.val n j) =
        pathTensor (((layers v).prod * terminal v).map (eval (nodes v n))) j.1 j.2) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n, ∀ ht : ∃ j, T v n j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i)) (T v n) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  have ha : 0 < (a + α) / 2 := by linarith
  filter_upwards [disc_height_actual (V := V) h hl ha k e B C hc,
    h.D_top.eventually (eventually_gt_atTop 0)] with i hi hD
  intro F I J N W _ _ _ _ _ hfield places t ht ht' L E point T P d Hc Hp
    hd' hC hP hd hcoeff hp hlen hE hL Kv _ embed layers terminal nodes hla hterm hn hT
    radius b hr hb v hv n hne
  exact (disc_shift_mono (disc_upperQ_mono (m := m i) hD hαa) (T v n) hne).trans
    (hi hfield places t ht ht' L E point T P d Hc Hp hd' hC hP hd hcoeff hp hlen
      hE hL Kv embed layers terminal nodes hla hterm hn hT radius b hr hb v hv n hne)

end Q484.Quant
