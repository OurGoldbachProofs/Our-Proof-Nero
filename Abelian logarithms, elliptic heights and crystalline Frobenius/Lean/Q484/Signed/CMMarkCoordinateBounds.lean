import Q484.Signed.CMMarkHIntegral

namespace Q484.Signed
open Q484.HeightGrid NumberField

variable {F K : Type} [NormedField F] [NumberField F] [NormedField K]
    [IsUltrametricDist K] {base : ℕ} {x y b : ℕ → F} {g₂ : F}

theorem cm_mark_h_embedded (σ : F →+* K) (jet : HJet x y b g₂) :
    HJet (σ ∘ x) (σ ∘ y) (σ ∘ b) (σ g₂) := by
  constructor
  · intro n
    simp only [Function.comp_apply, jet.dx]
  · intro n
    have h6 : σ (6 : F) = 6 := by simpa using map_natCast σ 6
    have h2 : σ (2 : F) = 2 := by simpa using map_natCast σ 2
    by_cases h : n = 0 <;> simp [jet.dy, map_sum, map_div₀, h, h6, h2]
  · intro n
    simp only [Function.comp_apply, jet.db]

theorem cm_mark_coordinate_bounds (σ : F →+* K) (jet : HJet x y b g₂)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F)^2 * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F)^3 * g₂ / 2 = algebraMap (𝓞 F) F z)
    {B : ℝ} (hB : 1 ≤ B)
    (hx' : ‖σ (x 0)‖ ≤ B) (hy' : ‖σ (y 0)‖ ≤ B^2) (hb' : ‖σ (b 0)‖ ≤ B)
    (hg' : ‖σ g₂ / 2‖ ≤ B^3) (n : ℕ) :
    let ok := fun (d : ℕ → F) (r : ℕ) =>
      (∃ z : 𝓞 F, ((base^(n+r) : ℕ) : F) * d n = algebraMap (𝓞 F) F z) ∧
      ‖σ (d n)‖ ≤ B^r * B^n
    ok x 1 ∧ ok y 2 ∧ ok b 1 := by
  obtain ⟨a,e,f⟩ := cm_mark_h_integral jet hx hy hb hg n
  obtain ⟨u,v,w⟩ := (cm_mark_h_embedded σ jet).bound hB hx' hy' hb' hg' n
  simp only [Function.comp_apply, pow_add, mul_comm (B^n)] at u v w
  simp only [Nat.cast_pow]
  exact ⟨⟨a,u⟩,⟨e,v⟩,⟨f,w⟩⟩

end Q484.Signed
