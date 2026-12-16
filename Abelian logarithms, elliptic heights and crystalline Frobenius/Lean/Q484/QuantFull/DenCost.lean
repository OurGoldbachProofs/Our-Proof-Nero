import Q484.CompareFull.ModelFinite

namespace Q484.QuantTheta
open Q484.CompareFull Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped NumberField Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem denCost {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hdim : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := J+full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [Field K] [NumberField K]
    (q : Fin k × β → G → Fin d → ZMod N) (_hq : ∀ r, Function.Bijective (q r))
    (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] (embed : ∀ v, K →+* Kv v)
    (_hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (_hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (_hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (_hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (v : ↥places),
    let den := Fintype.card (Fin k × β → G) * T.factorial
    0 < ‖(den:Kv v)‖ ∧ ‖(den:Kv v)‖⁻¹ * (2:ℝ)^(-30*((m:ℝ)*(D i:ℝ)^(a+1))) ≤
      (2:ℝ)^(-30*((m:ℝ)*(D i:ℝ)^a)) := by
  filter_upwards [jetCost scale hk hdim (show 0 < (1:ℕ) by decide),
    (scale.R_D 45 ha).bound (show (0:ℝ) < 1 by norm_num),
    scale.D_top.eventually (eventually_ge_atTop 2)] with i cost hR hd
  intro m N β R J P₁ full T nz nb G K _ _ _ _ q hq places Kv _ embed hover hnorm hint hunit v den
  obtain ⟨hE,he⟩ := cost (K := K) q hq
  simp only [one_pow, mul_one] at hE he
  have hn : den ≠ 0 := by
    change Ideal.span {(den:𝓞 K)} ≠ ⊥ at hE
    intro h
    simp [h] at hE
  have hnK : (den:K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hclear : IdealClears (Ideal.span {(den:𝓞 K)}) (den:K)⁻¹ := by
    intro z hz
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨t,?_⟩
    rw [map_mul, map_natCast, mul_comm (den:K), mul_assoc, mul_inv_cancel₀ hnK, mul_one]
  have hbound := modelIntegerBound places Kv embed hover hnorm hint hunit hE he v hclear
  rw [map_inv₀, map_natCast, norm_inv] at hbound
  have hne := (map_ne_zero_iff _ (embed v).injective).mpr hnK
  rw [map_natCast] at hne
  refine ⟨norm_pos_iff.mpr hne, (mul_le_mul_of_nonneg_right hbound (by positivity)).trans ?_⟩
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hd' : 2 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hp : 0 < (D i:ℝ) := by linarith
  have hcost : R ^ (45:ℕ) ≤ (D i:ℝ)^a := by
    change ‖R ^ (45:ℝ)‖ ≤ 1 * ‖(D i:ℝ)^a‖ at hR
    have hr : 0 < R := smoothR_pos _
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hr _), abs_of_pos (Real.rpow_pos_of_pos hp _)] at hR
    norm_cast at hR
  change (m:ℝ)*R^45 + -30*((m:ℝ)*(D i:ℝ)^(a+1)) ≤ -30*((m:ℝ)*(D i:ℝ)^a)
  rw [Real.rpow_add_one hp.ne', ← mul_assoc (m:ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) m)
  have hnon : 0 ≤ (m:ℝ)*(D i:ℝ)^a := by positivity
  linarith only [hmul,hnon,mul_le_mul_of_nonneg_left hd' hnon]

#print axioms denCost
end Q484.QuantTheta

