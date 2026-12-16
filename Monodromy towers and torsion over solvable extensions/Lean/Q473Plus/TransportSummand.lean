import Q473Plus.SummandImage

namespace Q473Plus
open Matrix
variable {p : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] {Γ : Type*} [Group Γ]
local notation "Small" => Matrix.GeneralLinearGroup N ℤ_[p]
local notation "Large" => Matrix.GeneralLinearGroup M ℤ_[p]

noncomputable def summand_of_conjugate_range (ρ : Γ →* Small) (σ : Γ →* Large)
    (b : Matrix M N ℤ_[p]) (r : Matrix N M ℤ_[p]) (split : r * b = 1)
    (inc : ∀ x, b * (ρ x).val = (σ x).val * b)
    (pr : ∀ x, r * (σ x).val = (ρ x).val * r)
    (a : Large) (G : Subgroup Large)
    (eq : ((MulAut.conj a).toMonoidHom.comp σ).range = G) :
    ImageSummand ρ.range G := by
  subst G
  let τ := (MulAut.conj a).toMonoidHom.comp σ
  have h (x : Γ) : a.val * b * (ρ x).val = (τ x).val * (a.val * b) := by
    change _ = a.val * (σ x).val * a.inv * (a.val * b)
    rw [Matrix.mul_assoc, inc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ a.inv a.val, a.inv_val, Matrix.mul_one]
  have k (x : Γ) : r * a.inv * (τ x).val = (ρ x).val * (r * a.inv) := by
    change r * a.inv * (a.val * (σ x).val * a.inv) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc r a.inv a.val,
      a.inv_val, Matrix.mul_one, pr, Matrix.mul_assoc]
  refine ⟨a.val * b, r * a.inv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc r a.inv a.val, a.inv_val, Matrix.mul_one, split]
  · rintro _ ⟨x,rfl⟩
    exact ⟨τ x, ⟨x,rfl⟩, h x⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨ρ x, ⟨x,rfl⟩, k x⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨ρ x, ⟨x,rfl⟩, h x⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨τ x, ⟨x,rfl⟩, k x⟩

end Q473Plus

