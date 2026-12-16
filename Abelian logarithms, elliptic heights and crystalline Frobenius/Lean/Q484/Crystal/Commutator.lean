import Mathlib

namespace Q484.Crystal

variable {G A B K V : Type*} [Group G] [Group A] [Group B]
  [Field K] [AddCommGroup V] [Module K V]

/-- §7, The two actions. The first representation may act nonfaithfully
on the translation space. We prove triviality in both original groups. -/
theorem twoFrame_commutator
    (ρ : G →* A) (π : G →* B) (σ : A →* (V ≃ₗ[K] V))
    (t : G → V) (cocycle : ∀ x y, t (x * y) = t x + σ (ρ x) (t y))
    (h g : G) (hπ : π h = 1) (hneg : ∀ v, σ (ρ h) v = -v)
    (gρ : ρ g = 1) :
    ρ (h * g * (g * h)⁻¹) = 1 ∧ π (h * g * (g * h)⁻¹) = 1 ∧
      t (h * g * (g * h)⁻¹) = -t g + -t g := by
  have first : ρ (h * g * (g * h)⁻¹) = 1 := by
    simp [gρ]
  refine ⟨first, by simp [hπ], ?_⟩
  have eq := cocycle (h * g * (g * h)⁻¹) (g * h)
  rw [mul_assoc (h * g), inv_mul_cancel, mul_one, first, map_one,
    cocycle h g, cocycle g h, hneg, gρ, map_one] at eq
  change t h + -t g = t (h * g * (g * h)⁻¹) + (t g + t h) at eq
  rw [eq_sub_iff_add_eq.mpr eq.symm]
  abel

/-- The open-image lift and the one-frame Kummer surjectivity are the
two upstream inputs. This step only needs odd characteristic or char zero. -/
theorem twoFrame_kummer_surjective
    (ρ : G →* A) (π : G →* B) (σ : A →* (V ≃ₗ[K] V))
    (t : G → V) (cocycle : ∀ x y, t (x * y) = t x + σ (ρ x) (t y))
    (h : G) (hπ : π h = 1) (hneg : ∀ v, σ (ρ h) v = -v)
    (kummer : ∀ v, ∃ g, ρ g = 1 ∧ t g = v) (two : (2 : K) ≠ 0) :
    ∀ v, ∃ c, ρ c = 1 ∧ π c = 1 ∧ t c = v := by
  intro v
  obtain ⟨g, gρ, gt⟩ := kummer (-((2 : K)⁻¹ • v))
  obtain ⟨first, second, translation⟩ :=
    twoFrame_commutator ρ π σ t cocycle h g hπ hneg gρ
  refine ⟨_, first, second, ?_⟩
  rw [translation, gt, neg_neg, ← two_smul K, smul_inv_smul₀ two]

end Q484.Crystal
