import Q484.Height.BernardiCoordinates

namespace Q484.Height
open Filter Topology
noncomputable section
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]

def bernardiAffineY (A : (W.map (Int.castRingHom ℚ)).Point) : ℚ :=
  if A = 0 then 0 else bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2

variable {l : Filter (W.map (Int.castRingHom ℚ)).Point}
    (origin : (∀ᶠ A in l, A ≠ 0 → bernardiY A ≠ 0) ∧
      Tendsto (fun A => (bernardiX A : ℚ_[p]) / (bernardiY A : ℚ_[p])) l (𝓝 0) ∧
      Tendsto (fun A => (bernardiY A : ℚ_[p])⁻¹) l (𝓝 0))
include origin

theorem bernardi_affine_origin_full :
    (∀ᶠ A in l, A ≠ 0 → bernardiAffineY W A ≠ 0) ∧
    Tendsto (fun A => (bernardiX A : ℚ_[p]) / (bernardiAffineY W A : ℚ_[p])) l (𝓝 0) ∧
    Tendsto (fun A => (bernardiAffineY W A : ℚ_[p])⁻¹) l (𝓝 0) := by
  let D := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    1 + ((W.a₁ : ℚ_[p]) * ((bernardiX A : ℚ_[p]) / (bernardiY A : ℚ_[p])) +
      (W.a₃ : ℚ_[p]) * (bernardiY A : ℚ_[p])⁻¹) / 2
  have c (a : ℚ_[p]) : Tendsto (fun _ : (W.map (Int.castRingHom ℚ)).Point => a) l (𝓝 a) :=
    tendsto_const_nhds
  have hd : Tendsto D l (𝓝 1) := by
    simpa [D] using (c 1).add ((((c W.a₁).mul origin.2.1).add
      ((c W.a₃).mul origin.2.2)).div (c 2) (by norm_num))
  have he : ∀ᶠ A in l, (bernardiAffineY W A : ℚ_[p]) = (bernardiY A : ℚ_[p]) * D A := by
    filter_upwards [origin.1] with A ha
    by_cases h : A = 0
    · simp [h, bernardiAffineY]
    have hn : (bernardiY A : ℚ_[p]) ≠ 0 := by exact_mod_cast ha h
    rw [bernardiAffineY, ite_eq_right h]
    unfold D
    push_cast
    field_simp
    <;> ring
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [origin.1, he, hd.eventually
      (continuousAt_id.eventually_ne (show id (1 : ℚ_[p]) ≠ 0 from one_ne_zero))]
      with A ha e d h
    have hn : (bernardiY A : ℚ_[p]) ≠ 0 := by exact_mod_cast ha h
    have ne : (bernardiAffineY W A : ℚ_[p]) ≠ 0 := by
      rw [e]
      exact mul_ne_zero hn d
    exact_mod_cast ne
  · have ht := origin.2.1.div hd one_ne_zero
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [he] with A e
    rw [Pi.div_apply, e]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  · have ht := origin.2.2.div hd one_ne_zero
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [he] with A e
    rw [Pi.div_apply, e, div_eq_mul_inv, mul_inv_rev, mul_comm]

theorem bernardi_affine_origin :
    let f := l ⊓ 𝓟 {A | A ≠ 0}
    let y := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2
    (∀ᶠ A in f, y A ≠ 0) ∧
    Tendsto (fun A => (bernardiX A : ℚ_[p]) / (y A : ℚ_[p])) f (𝓝 0) ∧
    Tendsto (fun A => (y A : ℚ_[p])⁻¹) f (𝓝 0) := by
  intro f y
  obtain ⟨hn,hx,hy⟩ := bernardi_affine_origin_full W p origin
  have hfl : f ≤ l := inf_le_left
  have h0 : ∀ᶠ A in f, A ≠ 0 := by
    exact (show f ≤ 𝓟 {A | A ≠ 0} from inf_le_right) (show {A | A ≠ 0} ∈
      𝓟 {A : (W.map (Int.castRingHom ℚ)).Point | A ≠ 0} from Set.Subset.rfl)
  refine ⟨?_, (hx.mono_left hfl).congr' ?_, (hy.mono_left hfl).congr' ?_⟩
  · filter_upwards [hn.filter_mono hfl, h0] with A h ha
    simpa [bernardiAffineY, ha, y] using h ha
  · filter_upwards [h0] with A ha
    simp [bernardiAffineY, ha, y]
  · filter_upwards [h0] with A ha
    simp [bernardiAffineY, ha, y]

end
end Q484.Height
