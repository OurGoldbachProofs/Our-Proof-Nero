import Q484.Upper.NodeSizeEnvelope
import Q484.Upper.NodeSelectionScale
import Q484.Upper.TargetJetSize
import Q484.Stopping.NodeExtras
import Q484.Compression.CosetPowerScale

namespace Q484.Upper
open Q484.Scales Q484.Smooth Q484.Compression Q484.Stopping Filter
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem resolvedWidth {M j B d J₀ : ℕ} (hm : 1 ≤ M) (hj : 0 < j)
    (hJ₀ : J₀ ≤ M^2) [NeZero (M^j)] :
    let P := ↥((fullSelectionIndices (Fin j) (Fin B × Fin d))ᶜ)
    Fintype.card ((P → ZMod (M^j)) × (Fin j × Fin B → JetIndex d J₀)) ≤
      M^((j*(d+1)^j + 2*d*j)*(1+B)^j) := by
  intro P
  have hs := selectionCardBound (Fin j) (Fin B × Fin d)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hs
  have hp : Fintype.card P ≤ (d+1)^j*(1+B)^j := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (hs.trans ?_)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hb : B ≤ (1+B)^j := (Nat.le_add_left B 1).trans (Nat.le_self_pow hj.ne' _)
  have hw := (coordinate_jet_bound d J₀).trans (Nat.pow_le_pow_left hJ₀ d)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [add_mul, pow_add, mul_assoc j, mul_assoc (2*d), pow_mul M j, pow_mul M (2*d),
    pow_mul M 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (one_le_pow₀ hm) hp)
    ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right (one_le_pow₀ (one_le_pow₀ hm))
      (Nat.mul_le_mul_left j hb)))

theorem resolvedScales {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {j d : ℕ}
    (hj : 2 ≤ j) {a₀ : ℝ} (ha₀ : 0 < a₀) (C : ℝ) {z : ℝ} (hz : 41 ≤ z)
    (exponent : ℝ) :
    ∀ᶠ i in atTop,
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let κ := ↥(allSelections (Fin j) (β × Fin d))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W := (P₁ → ZMod N) × (Fin j × β → JetIndex d J₀)
    let full := collapsedFull P₁ (Fin j → β)
    ∀ [NeZero N] {D X : Type} [Fintype D] [Fintype X] (n₀ : ℕ),
    n₀ ≤ d^j → Fintype.card D ≤ N^(d^j) → Fintype.card X ≤ 2^(A/2) →
    4 ≤ M ∧ full.card ≤ M ∧ Fintype.card X ≤ 2^(M^4) ∧
    16*((M:ℝ)*R^exponent) ≤ precision a₀ M (deg i) ∧ 4 ≤ R ∧
    (Fintype.card κ:ℝ) ≤ R^(1:ℝ) ∧ 2 ≤ A ∧ full.card ≤ A ∧ 1+n₀ ≤ A^500 ∧
    (Fintype.card D:ℝ) ≤ (2:ℝ)^(R^z) ∧
    (Fintype.card W:ℝ) ≤ (2:ℝ)^((M:ℝ)*R^z) ∧
    (Fintype.card κ:ℝ) ≤ (2:ℝ)^(R^z) ∧
    (∀ U : Fin j → ℕ, (∀ t, (U t:ℝ) ≤ (M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C) →
      ((∏ t, U t:ℕ):ℝ) ≤ (2:ℝ)^(R^z)) ∧
    (N:ℝ) ≤ (2:ℝ)^(R^z) ∧ (full.card:ℝ) ≤ (M:ℝ)*R^z ∧
    ((fullᶜ).card:ℝ) ≤ (2:ℝ)^(R^z) ∧ (k:ℝ) ≤ R^z ∧
    (jetOrder M:ℝ) ≤ (M:ℝ)*R^z := by
  have hj' : 0 < j := by omega
  have hz' : 1 ≤ z := by linarith
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 4),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    scale.physical_limit hj', ((U_top hj').comp scale.m_top).eventually
      (eventually_ge_atTop (1+d^j)), node_extras scale hj 0 (by norm_num : (42:ℝ) ≤ 42),
    scale.absorb 1 16 0 exponent (by positivity : 0 < 2*a₀),
    nodeSelectionScale scale (Fin d) j (by norm_num : (0:ℝ) < 1) (by linarith : 0 < z),
    nodeSizeEnvelope scale hj' hz (j*(d+1)^j + 2*d*j),
    nodeRegisterEnvelope scale hj' hz d, scale.m_top.eventually (targetJetSize j d),
    coset_power_scale scale j (2*a₀) C z hz',
    coset_power_scale scale (j*(d^j)) 0 0 z hz'] with i hm hr hu hdim hex hp hs henv hk hjet hprod hD
  intro M R A N β k J₀ κ P₁ W full nz D X _ _ n₀ hn₀ hd hx
  have hm' : 1 ≤ M := by exact le_trans (by decide : 1 ≤ 4) hm
  have ha : 1024 ≤ A := hu.1
  have h500 : A ≤ A^500 := Nat.le_self_pow (by decide : 500 ≠ 0) A
  have ham : A ≤ M := h500.trans hu.2.1
  have hf : full.card ≤ A := by
    simp only [full, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
      β, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 1) j).trans hex.2.2.2.2.2
  have he : (fullᶜ).card = Fintype.card P₁ := by
    simp only [full, Finset.card_compl, Fintype.card_sum, collapsedFull,
      Finset.card_map, Finset.card_univ, Nat.add_sub_cancel]
  have hsub : Fintype.card P₁ ≤ Fintype.card κ :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hR : 4 ≤ R := hr
  refine ⟨hm, hf.trans ham, hx.trans (Nat.pow_le_pow_right (by decide) hex.2.2.2.1),
    ?_, hR, hs.1, by omega, hf, ?_, ?_, ?_, hs.2, fun U hU => (hprod U hU).1,
    henv.1, ?_, ?_, hk, henv.2.2.1⟩
  · rw [Real.rpow_zero, mul_one] at hp
    unfold precision
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  · exact ((Nat.add_le_add_left hn₀ 1).trans hdim).trans h500
  · have hh := (hD (fun _ => 0) (fun _ => by simp)).2
    rw [pow_mul] at hh
    exact (Nat.cast_le.mpr hd).trans hh
  · have hw : Fintype.card W ≤ M^((j*(d+1)^j + 2*d*j)*(1+⌈Scales.X M^3⌉₊)^j) :=
      resolvedWidth hm' hj' hjet.1
    exact (Nat.cast_le.mpr hw).trans henv.2.2.2.2
  · exact (Nat.cast_le.mpr (hf.trans ham)).trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (Real.one_le_rpow (by linarith) (by linarith)))
  · rw [he]
    exact (Nat.cast_le.mpr hsub).trans hs.2

end Q484.Upper
