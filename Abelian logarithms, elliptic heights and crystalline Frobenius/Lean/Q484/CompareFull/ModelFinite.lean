import Q484.CompareFull.JetDen
import Q484.CompareFull.JetCost

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped NumberField Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem modelIntegerBound {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] (embed : ∀ v, K →+* Kv v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    {n : ℕ} {A : ℝ} (hne : Ideal.span {(n : 𝓞 K)} ≠ ⊥)
    (hcost : normalizedLogNorm (Ideal.span {(n : 𝓞 K)}) ≤ A*Real.log 2)
    (v : ↥places) {x : K} (hx : IdealClears (Ideal.span {(n : 𝓞 K)}) x) :
    ‖embed v x‖ ≤ (2:ℝ)^A := by
  have hn : n ≠ 0 := by
    intro he
    simp [he] at hne
  rw [normalizedLogNorm_natCast] at hcost
  have hsize : (n:ℝ) ≤ (2:ℝ)^A := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by norm_num)]
    exact hcost
  have hlow : 1 ≤ ‖embed v (n:K)‖ * (n:ℝ) := by
    have hp : p.Prime := Fact.out
    obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hmem : (t:𝓞 K) ∉ v.val := by
      intro hm
      have h : (t:ℤ) ∈ Ideal.span {(p:ℤ)} := by
        rw [(hover v.val v.property).1]
        change algebraMap ℤ (𝓞 K) (t:ℤ) ∈ v.val
        simpa using hm
      have hd : (p:ℤ) ∣ (t:ℤ) := Ideal.mem_span_singleton.mp h
      exact ht (by exact_mod_cast hd)
    have ht' := hunit v (t:𝓞 K) hmem
    rw [map_natCast] at ht'
    have ht0 : t ≠ 0 := by intro h; simp [h] at ht
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [he, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, norm_mul, norm_pow, hnorm,
      ht', mul_one, Nat.cast_mul, Nat.cast_pow, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
    exact ht1
  obtain ⟨z,hz⟩ := hx _ (Ideal.mem_span_singleton_self _)
  have hv := hint v z
  rw [← hz, map_natCast, map_mul, norm_mul] at hv
  have hpos : 0 < ‖embed v (n:K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (embed v).injective).mpr (Nat.cast_ne_zero.mpr hn))
  exact (le_of_mul_le_mul_left (hv.trans hlow) hpos).trans hsize

theorem modelFinite {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d c₀ p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hdim : 0 < d) (hc₀ : 0 < c₀)
    {u z : ℝ} (hu : 45 ≤ u) (huz : u+3 ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (_hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (_hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (_hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    {b : ℝ} (_hb : 0 ≤ b)
    (_hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (_hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ w, NormedField (Kv w)] (embed : ∀ w, K →+* Kv w)
    (_hover : ∀ w ∈ places, w.LiesOver (Ideal.span {(p : ℤ)}))
    (_hnorm : ∀ w, ‖embed w (p : K)‖ = (p : ℝ)⁻¹)
    (_hint : ∀ w, ∀ y : 𝓞 K, ‖embed w (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (_hunit : ∀ w, ∀ y : 𝓞 K, y ∉ w.val → ‖embed w (algebraMap (𝓞 K) K y)‖ = 1)
    (_hleftLocal : ∀ w r f i j, ‖embed w (left r f i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ w l i j, ‖embed w (single l i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(z+1)) := by
  filter_upwards [jetCost scale hk hdim hc₀,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i cost hr
  intro m N β R J₀ J P₁ full nz nb G K _ _ _ _ _ S q hq χ hχ ζ hroot v b hb hdv hall
    left places Kv _ embed hover hnorm hint hunit hleft P T₁ right single w l i j
  have hR : 1 ≤ R := hr
  have hleft' : (2:ℝ)^((m:ℝ)*R^u) ≤ (2:ℝ)^((m:ℝ)*R^(z+1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _))
  rcases l with ⟨r,f⟩ | a
  · change ‖embed w (fieldOriginalShift T₁ (Subtype P) r (left r f) i j)‖ ≤ _
    simp only [fieldOriginalShift, Matrix.of_apply]
    split_ifs
    · exact (hleft w r f _ _).trans hleft'
    all_goals simp only [map_zero, norm_zero]; positivity
  · obtain ⟨hE,he⟩ := cost (K := K) q hq
    obtain ⟨hd,_⟩ := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
    have hbound := modelIntegerBound places Kv embed hover hnorm hint hunit hE he w (hd a i j)
    refine hbound.trans (le_trans ?_ hleft')
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num; exact hu)

end Q484.CompareFull
