import Q484.ReceivingFull.ReceivingScales
namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout MvPolynomial
open Q484.ReceivingFull Q484.PositiveSection
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem paper_order_le (m k : ℕ) :
    jetOrder m ≤ m * ⌈smoothR m⌉₊^(k+65) := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : 1 ≤ (⌈smoothR m⌉₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌈smoothR m⌉₊ from Nat.ceil_pos.mpr (smoothR_pos m))
  exact (pow_le_pow_left₀ (smoothR_pos m).le (Nat.le_ceil _) 40).trans
    (pow_le_pow_right₀ h (by omega))

theorem paper_cutoff_mono {i j : ℕ} (h : i ≤ j) (bits deg : ℕ)
    (radius δ P : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1) :
    discCutoff bits deg i radius δ P ≤ discCutoff bits deg j radius δ P := by
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hd1))))) le_rfl)
    (Real.log_nonneg (by norm_num))

theorem paper_card_mono {i j : ℕ} (h : i ≤ j) (l : ℕ) (G : Type) [Fintype G] :
    Real.log (Fintype.card (JetIndex l i × G) : ℝ) ≤
      Real.log (Fintype.card (JetIndex l j × G) : ℝ) ∨
    Fintype.card (JetIndex l i × G) = 0 := by
  by_cases hzero : Fintype.card (JetIndex l i × G) = 0
  · exact Or.inr hzero
  left
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero)
  rw [Nat.cast_le, Fintype.card_prod, Fintype.card_prod]
  apply Nat.mul_le_mul_right
  exact Fintype.card_le_of_injective
    (fun x : JetIndex l i => (⟨x.val,x.property.trans_le h⟩ : JetIndex l j))
    (fun _ _ e => Subtype.ext (congrArg (fun z : JetIndex l j => z.val) e))

theorem paper_tower_candidate {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a)
    {V : Type} [Fintype V] (k d₀ d w e : ℕ) (hd₀ : k+75 ≤ d₀)
    (A radius δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let M := ⌈precision 0 (m i) (D i) * R^((d₀+1 : ℕ) : ℝ)⌉₊
    let J := jetOrder (m i)
    let P := precision a (m i) (D i)
    let deg := d*(M+1)
    let bits := deg*(Fintype.card V + w*⌈Real.logb 2 R⌉₊)+1+M/2+1
    ∀ r : ℝ, r ≤ (m i : ℝ)*R^e →
    let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1 (Real.exp (A*M)*Real.exp r+2))
    (bits : ℝ) ≤ P ∧ (J : ℝ) ≤ P ∧ (deg : ℝ) ≤ P ∧ Hq ≤ P ∧
    ∀ {K F U : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
      (q : U → MvPolynomial V F), (∀ u, (q u).totalDegree ≤ deg) →
      (∀ (ψ : F →+* ℂ) u b, ‖ψ ((q u).coeff b)‖ ≤ Real.exp Hq) →
      (discCutoff bits deg J radius δ (2*P) : ℝ) ≤ P*R^d₀ ∧
      (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
      ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤
        (2 : ℝ)^(P*R^d₀) := by
  filter_upwards [tower_candidate (V := V) scale ha k d₀ d w e hd₀ A radius δ hA hδ hd1]
    with i h
  intro R M J P deg bits r hr Hq
  obtain ⟨hb,hj,hd,hq,hall⟩ := h r hr
  have hJ := paper_order_le (m i) k
  refine ⟨hb,(Nat.cast_le.mpr hJ).trans hj,hd,hq,?_⟩
  intro K F U _ _ _ _ q hdeg hpA
  obtain ⟨hcut,hd',hmass⟩ := hall (K := K) q hdeg hpA
  exact ⟨(Nat.cast_le.mpr (paper_cutoff_mono hJ bits deg radius δ (2*P) hδ hd1)).trans hcut,
    hd',hmass⟩

#print axioms paper_tower_candidate
end Q484.ChartPhysical
