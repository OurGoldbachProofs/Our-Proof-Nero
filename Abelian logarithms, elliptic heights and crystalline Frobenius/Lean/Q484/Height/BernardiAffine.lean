import Mathlib

namespace Q484.Height
open WeierstrassCurve IsLocalRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) {x y u w : R}

/-- The negative of the x-partial on the diagonal. -/
def bernardiSecant (x y u : R) : R :=
  x^2 + x*u + u^2 + W.a₂*(x+u) + W.a₄ - W.a₁*y

theorem bernardiAffine_factor (P : W.Equation x y) (Q : W.Equation u w) :
    (x-u) * bernardiSecant W x y u =
      (y-w) * (y+w+W.a₁*u+W.a₃) := by
  rw [Affine.equation_iff] at P Q
  unfold bernardiSecant
  linear_combination Q - P

variable [IsLocalRing R]

/-- At a smooth residue point fixed by inversion the y-partial vanishes,
so the x-partial is a unit. The proof also works in residue characteristic two. -/
theorem bernardiAffine_unit
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (fixed : residue R (2*y + W.a₁*x + W.a₃) = 0)
    (same : residue R x = residue R u) :
    IsUnit (bernardiSecant W x y u) := by
  have h := ((W.map (residue R)).nonsingular_iff' _ _).mp smooth
  simp only [Affine.map, map_a₁, map_a₂, map_a₃, map_a₄] at h
  simp only [map_add, map_mul, map_ofNat] at fixed
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro he
  unfold bernardiSecant at he
  simp only [map_sub, map_add, map_mul, map_pow, ← same] at he
  rcases h.2 with hx | hy
  · apply hx
    linear_combination -he
  · exact hy fixed

theorem bernardiAffine_order (P : W.Equation x y) (Q : W.Equation u w)
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (fixed : residue R (2*y + W.a₁*x + W.a₃) = 0)
    (same : residue R x = residue R u)
    (v : AddValuation R (WithTop ℤ)) (units : ∀ r, IsUnit r → v r = 0) :
    v (x-u) = v (y-w) + v (y+w+W.a₁*u+W.a₃) := by
  have h := congrArg v (bernardiAffine_factor W P Q)
  rw [v.map_mul, v.map_mul, units _ (bernardiAffine_unit W smooth fixed same), add_zero] at h
  exact h

omit [IsLocalRing R] in
private theorem bernardi_pair_ideal {d a c : R}
    (unit : IsUnit c) (b : R) (fac : d * c = a * b) :
    Ideal.span ({d,a} : Set R) = Ideal.span ({a} : Set R) := by
  obtain ⟨s, hs⟩ := unit.exists_right_inv
  have hd : d = a * (b * s) := by rw [← mul_assoc, ← fac, mul_assoc, hs, mul_one]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro r (hr | hr)
    · subst r
      exact Ideal.mem_span_singleton.mpr ⟨_, hd⟩
    · exact Ideal.subset_span hr
  · exact Ideal.span_mono (by simp)

omit [IsLocalRing R] in
theorem bernardiAffine_ideals (P : W.Equation x y) (Q : W.Equation u w)
    (unit : IsUnit (bernardiSecant W x y u)) :
    Ideal.span ({x-u,y-w} : Set R) = Ideal.span ({y-w} : Set R) ∧
    Ideal.span ({x-u,y+w+W.a₁*u+W.a₃} : Set R) =
      Ideal.span ({y+w+W.a₁*u+W.a₃} : Set R) := by
  have h := bernardiAffine_factor W P Q
  exact ⟨bernardi_pair_ideal unit _ h, bernardi_pair_ideal unit _ (h.trans (mul_comm _ _))⟩

end Q484.Height
