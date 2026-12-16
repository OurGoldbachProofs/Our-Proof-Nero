import Q484.Compression.GridCoset

namespace Q484.Compression
variable {S J τ : Type*} [AddCommGroup S] [Fintype J]
    [Fintype τ] [DecidableEq τ] {N : ℕ} [NeZero N]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H] (T : AddSubgroup S) (f : H ≃ T)

noncomputable def cosetLabelEquiv : S ≃ (S ⧸ T) × H :=
  (cosetSplit T).trans ((Equiv.refl _).prodCongr f.symm)

theorem coset_atom (χ : J → AddChar S ℂ) (δ : J → τ → ℤ)
    (hχ : ∀ j t, χ j (f t).val = gridLabel H (δ j) t)
    (a : ℂ) (t : J → S) :
    let e := cosetLabelEquiv H T f
    a * (∏ j, χ j (t j)) =
      (a * ∏ j, χ j (cosetRep T (e (t j)).1)) *
        ∏ j, gridLabel H (δ j) (e (t j)).2 := by
  intro e
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (a * ·) (Finset.prod_congr rfl fun j _ => ?_)
  rw [← hχ, ← AddChar.map_add_eq_mul]
  have h := e.symm_apply_apply (t j)
  exact congrArg (χ j) h.symm

end Q484.Compression
