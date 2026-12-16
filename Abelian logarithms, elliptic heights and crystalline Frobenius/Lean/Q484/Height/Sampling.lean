import Mathlib

namespace Q484.Height

variable {F I J S : Type*} [Field F]

/-- The last coordinate stores both pure columns. J indexes the marked pairs. -/
abbrev SampleSpace (F I J S : Type*) := F × (I → F × F) × (J → F) × S

variable [AddCommGroup S] [Module F S]
variable (row : J → I) (n : F) (l : I → F × F) (q χ g : J → F)

/-- (hp-K). The inverse uses the recovered vector in the central correction. -/
def sampleShear : SampleSpace F I J S ≃ₗ[F] SampleSpace F I J S where
  toFun u := (u.1, fun i => u.2.1 i - (n * u.1) • l i,
    fun j => u.2.2.1 j - χ j * (u.2.1 (row j)).1 +
      q j * (u.2.1 (row j)).2 - n * u.1 * g j, u.2.2.2)
  invFun u := (u.1, fun i => u.2.1 i + (n * u.1) • l i,
    fun j => u.2.2.1 j + χ j * (u.2.1 (row j) + (n * u.1) • l (row j)).1 -
      q j * (u.2.1 (row j) + (n * u.1) • l (row j)).2 + n * u.1 * g j, u.2.2.2)
  left_inv := by
    intro u
    simp only [sub_add_cancel]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext j
    ring
  right_inv := by
    intro u
    simp only [add_sub_cancel_right]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext j
    ring
  map_add' := by
    intro u v
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i
      change (u.2.1 i + v.2.1 i) - (n * (u.1 + v.1)) • l i =
        (u.2.1 i - (n * u.1) • l i) + (v.2.1 i - (n * v.1) • l i)
      rw [mul_add, add_smul]
      abel
    · funext j
      change (u.2.2.1 j + v.2.2.1 j) - χ j * ((u.2.1 (row j)).1 + (v.2.1 (row j)).1) +
        q j * ((u.2.1 (row j)).2 + (v.2.1 (row j)).2) - n * (u.1 + v.1) * g j =
        (u.2.2.1 j - χ j * (u.2.1 (row j)).1 + q j * (u.2.1 (row j)).2 - n * u.1 * g j) +
        (v.2.2.1 j - χ j * (v.2.1 (row j)).1 + q j * (v.2.1 (row j)).2 - n * v.1 * g j)
      ring
  map_smul' := by
    intro c u
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i
      change c • u.2.1 i - (n * (c * u.1)) • l i =
        c • (u.2.1 i - (n * u.1) • l i)
      rw [smul_sub, smul_smul, mul_left_comm n c]
    · funext j
      change c * u.2.2.1 j - χ j * (c * (u.2.1 (row j)).1) +
        q j * (c * (u.2.1 (row j)).2) - n * (c * u.1) * g j =
        c * (u.2.2.1 j - χ j * (u.2.1 (row j)).1 + q j * (u.2.1 (row j)).2 - n * u.1 * g j)
      ring

/-- (hp-increment) pointwise, given the forward frame formula for M.
The analytic identification of the frame is a separate obligation. -/
theorem sample_increment (D M : SampleSpace F I J S ≃ₗ[F] SampleSpace F I J S)
    (τ : F) (forward : ∀ u, M u =
      (sampleShear row n l q χ g).symm (D.symm (τ • u)))
    (v : SampleSpace F I J S) :
    τ • M.symm v = D (sampleShear row n l q χ g v) := by
  have h := forward (M.symm v)
  rw [M.apply_symm_apply] at h
  exact (show D (sampleShear row n l q χ g v) = τ • M.symm v by
    calc
      _ = D (sampleShear row n l q χ g
        ((sampleShear row n l q χ g).symm (D.symm (τ • M.symm v)))) :=
          congrArg (fun w => D (sampleShear row n l q χ g w)) h
      _ = _ := by simp).symm

/-- (hp-function) after (hp-finaljet), before applying the exponential. -/
theorem sample_recombine (x : F) (u : SampleSpace F I J S) :
    (∀ i, (sampleShear row n l q χ g u).2.1 i + (n * (x + u.1)) • l i =
      u.2.1 i + (n * x) • l i) ∧
    (∀ j, (sampleShear row n l q χ g u).2.2.1 j + n * (x + u.1) * g j =
      u.2.2.1 j - χ j * (u.2.1 (row j)).1 + q j * (u.2.1 (row j)).2 + n * x * g j) := by
  constructor
  · intro i
    change u.2.1 i - (n * u.1) • l i + (n * (x + u.1)) • l i = _
    rw [mul_add, add_smul]
    abel
  · intro j
    change u.2.2.1 j - χ j * (u.2.1 (row j)).1 + q j * (u.2.1 (row j)).2 -
      n * u.1 * g j + n * (x + u.1) * g j = _
    ring

end Q484.Height
