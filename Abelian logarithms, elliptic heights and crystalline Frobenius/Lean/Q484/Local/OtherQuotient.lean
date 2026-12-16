import Q484.Projection.GGKEnvelope
import Q484.AddChange.Multiply
import Q484.AddChange.LetterSum

namespace Q484.Local
open Q484.AddChange

variable {F : Type*} [Field F] [NumberField F]

/-- In projective coordinates inversion swaps the two entries and rescales
by a common nonzero factor. The latter preserves height by the product formula. -/
theorem affineInverseHeight {x : F} (hne : x ≠ 0) :
    affineHeight (fun _ : Unit => x⁻¹) = affineHeight (fun _ : Unit => x) := by
  let z := fun i : Option Unit => i.elim (1 : F) (fun _ => x)
  let e := Equiv.swap (none : Option Unit) (some ())
  have he : (fun i : Option Unit => i.elim (1 : F) (fun _ => x⁻¹)) =
      x⁻¹ • (z ∘ e) := by
    funext i
    rcases i with _ | ⟨⟩
    · simp [z, e, hne]
    · simp [z, e]
  unfold affineHeight
  rw [he, Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hne),
    Height.logHeight_comp_equiv]

theorem otherInverse {Q : F → Prop} {G : ℝ} (hq : jointEnvelope Q G)
    {x : F} (hx : Q x) (hne : x ≠ 0) :
    jointEnvelope (fun z => x⁻¹ = z) G := by
  have h := affine_of_joint (fun _ : Unit => x) (H := G)
    (hq.mono (by rintro _ ⟨_, rfl⟩; exact hx) le_rfl)
  rw [← affineInverseHeight hne] at h
  exact (joint_of_affine (fun _ : Unit => x⁻¹)).mono
    (by rintro _ rfl; exact ⟨(), rfl⟩) h

theorem otherQuotientFamily {P Q : F → Prop} {H G : ℝ}
    (hp : jointEnvelope P H) (hq : jointEnvelope Q G)
    {x : F} (hx : Q x) (hne : x ≠ 0) (m : ℕ) :
    jointEnvelope (fun z => z = 0 ∨ ∃ y k, P y ∧ k ≤ m ∧ y / x ^ k = z)
      (H + m * G) := by
  refine (jointEnvelope_multiply hp (otherInverse hq hx hne) m).mono ?_ le_rfl
  rintro z (hz | ⟨y,k,hy,hk,rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨y,x⁻¹,k,hy,rfl,hk,by rw [div_eq_mul_inv, inv_pow]⟩

theorem otherQuotient {P Q : F → Prop} {H G : ℝ}
    (hp : jointEnvelope P H) (hq : jointEnvelope Q G)
    {x : F} (hx : Q x) (hne : x ≠ 0) (m : ℕ) :
    jointEnvelope (fun z => ∃ y, P y ∧ y / x ^ m = z) (H + m * G) := by
  refine (otherQuotientFamily hp hq hx hne m).mono ?_ le_rfl
  rintro z ⟨y,hy,he⟩
  exact Or.inr ⟨y,m,hy,le_rfl,he⟩

end Q484.Local
