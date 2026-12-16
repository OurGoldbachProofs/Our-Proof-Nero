import Mathlib

namespace Q484.Crystal

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D]
  {ℓ : ℕ} [NeZero ℓ]

abbrev LevelPlane (ℓ : ℕ) := Fin 2 → ZMod ℓ

/-- The basis of the quotient is adjusted on the right, before applying f. -/
def adjustedLevel (f : E →+ D) (i : LevelPlane ℓ →+ E)
    (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ) : LevelPlane ℓ →+ D :=
  f.comp (i.comp C.symm.toLinearMap.toAddMonoidHom)

theorem adjustedLevel_eq (f : E →+ D) (i : LevelPlane ℓ →+ E)
    (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ) (β : E →+ E) (h : D ≃+ E)
    (hf : ∀ x, h (f x) = β x) (hC : ∀ x, β (i x) = i (C x))
    (v : LevelPlane ℓ) : h (adjustedLevel f i C v) = i v := by
  change h (f (i (C.symm v))) = i v
  rw [hf, hC, LinearEquiv.apply_symm_apply]

/-- §7, line 2829. The degree and kernel hypotheses concern geometric
endomorphisms only, here evaluated at the difference with the identity. -/
theorem fullLevel_rigid (hℓ : 5 ≤ ℓ) (i : LevelPlane ℓ →+ E)
    (hi : Function.Injective i) (u : E ≃+ E)
    (deg : (E →+ E) → ℕ)
    (parallelogram : deg (u.toAddMonoidHom + AddMonoidHom.id E) +
      deg (u.toAddMonoidHom - AddMonoidHom.id E) =
      2 * deg u.toAddMonoidHom + 2 * deg (AddMonoidHom.id E))
    (du : deg u.toAddMonoidHom = 1) (di : deg (AddMonoidHom.id E) = 1)
    (kernel : ∀ g : E →+ E, g = u.toAddMonoidHom - AddMonoidHom.id E → g ≠ 0 →
      Finite g.ker ∧ Nat.card g.ker ≤ deg g)
    (fixes : ∀ x, u (i x) = i x) : u = AddEquiv.refl E := by
  let g := u.toAddMonoidHom - AddMonoidHom.id E
  have hz : g = 0 := by
    by_contra hn
    obtain ⟨hf, hb⟩ := kernel g rfl hn
    let lift : LevelPlane ℓ → g.ker := fun v => ⟨i v, by
      change u (i v) - i v = 0
      exact sub_eq_zero.mpr (fixes v)⟩
    have hl : Function.Injective lift := fun _ _ h => hi (congrArg Subtype.val h)
    have hcard := Nat.card_le_card_of_injective lift hl
    have hc : Nat.card (LevelPlane ℓ) = ℓ ^ 2 := by
      simp [LevelPlane, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    have hlow : 25 ≤ ℓ ^ 2 := by nlinarith
    change Nat.card g.ker ≤ deg (u.toAddMonoidHom - AddMonoidHom.id E) at hb
    omega
  have he : u.toAddMonoidHom = AddMonoidHom.id E := sub_eq_zero.mp hz
  exact AddEquiv.ext (fun x => DFunLike.congr_fun he x)

/-- The isomorphism coming from a fixed point specializes to the specified
identification, hence its composite with the quotient specializes to β. -/
theorem fullLevel_identification (hℓ : 5 ≤ ℓ) (i : LevelPlane ℓ →+ E)
    (hi : Function.Injective i) (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (f : E →+ D) (β : E →+ E) (h k : D ≃+ E)
    (hf : ∀ x, h (f x) = β x) (hC : ∀ x, β (i x) = i (C x))
    (hk : ∀ v, k (adjustedLevel f i C v) = i v)
    (deg : (E →+ E) → ℕ)
    (parallelogram : ∀ u : E ≃+ E, u = h.symm.trans k →
      deg (u.toAddMonoidHom + AddMonoidHom.id E) +
      deg (u.toAddMonoidHom - AddMonoidHom.id E) =
      2 * deg u.toAddMonoidHom + 2 * deg (AddMonoidHom.id E))
    (du : deg (h.symm.trans k).toAddMonoidHom = 1) (di : deg (AddMonoidHom.id E) = 1)
    (kernel : ∀ g : E →+ E, g = (h.symm.trans k).toAddMonoidHom - AddMonoidHom.id E →
      g ≠ 0 → Finite g.ker ∧ Nat.card g.ker ≤ deg g) :
    k = h ∧ ∀ x, k (f x) = β x := by
  have hu := fullLevel_rigid hℓ i hi (h.symm.trans k) deg (parallelogram _ rfl) du di
    kernel (by
      intro v
      change k (h.symm (i v)) = i v
      have e := adjustedLevel_eq f i C β h hf hC v
      rw [show h.symm (i v) = adjustedLevel f i C v from
        (congrArg h.symm e.symm).trans (h.symm_apply_apply _), hk])
  have eq : k = h := by
    ext y
    have hy := DFunLike.congr_fun hu (h y)
    change k (h.symm (h y)) = h y at hy
    rwa [h.symm_apply_apply] at hy
  exact ⟨eq, eq.symm ▸ hf⟩

end Q484.Crystal
