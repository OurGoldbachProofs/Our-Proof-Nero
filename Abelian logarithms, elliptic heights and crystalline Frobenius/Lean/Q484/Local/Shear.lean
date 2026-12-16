import Mathlib

namespace Q484.Local

variable {R V W I : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The triangular change of tangent coordinates K_z in jetinterpolation.
The column index may also be empty. -/
def jetShear (z : V) :
    (R × V × (I → V)) ≃ₗ[R] (R × V × (I → V)) where
  toFun a := (a.1, a.2.1 - a.1 • z, a.2.2)
  invFun a := (a.1, a.2.1 + a.1 • z, a.2.2)
  left_inv := by
    rintro ⟨x, v, S⟩
    simp
  right_inv := by
    rintro ⟨x, v, S⟩
    simp
  map_add' := by
    rintro ⟨x, v, S⟩ ⟨y, w, T⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change v + w - (x + y) • z = (v - x • z) + (w - y • z)
    rw [add_smul]
    abel
  map_smul' := by
    rintro c ⟨x, v, S⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change c • v - (c * x) • z = c • (v - x • z)
    rw [smul_sub, mul_smul]

/-- Period coordinates to tangent coordinates, acting columnwise. -/
def jetPeriod (Ω : W ≃ₗ[R] V) :
    (R × W × (I → W)) ≃ₗ[R] (R × V × (I → V)) where
  toFun a := (a.1, Ω a.2.1, fun i => Ω (a.2.2 i))
  invFun a := (a.1, Ω.symm a.2.1, fun i => Ω.symm (a.2.2 i))
  left_inv := by
    rintro ⟨x, v, S⟩
    simp
  right_inv := by
    rintro ⟨x, v, S⟩
    simp
  map_add' := by
    intro a b
    apply Prod.ext
    · rfl
    apply Prod.ext
    · exact map_add Ω _ _
    · funext i
      exact map_add Ω _ _
  map_smul' := by
    intro c a
    apply Prod.ext
    · rfl
    apply Prod.ext
    · exact map_smul Ω _ _
    · funext i
      exact map_smul Ω _ _

/-- The map M^{-1} in lines 955–959. -/
def jetIncrement (Ω : W ≃ₗ[R] V) (z : V) :
    (R × V × (I → V)) ≃ₗ[R] (R × W × (I → W)) :=
  (jetShear z).trans (jetPeriod Ω).symm

theorem jetIncrement_apply (Ω : W ≃ₗ[R] V) (z : V) (x : R) (v : V) (S : I → V) :
    jetIncrement Ω z (x, v, S) =
      (x, Ω.symm (v - x • z), fun i => Ω.symm (S i)) := rfl

theorem jetIncrement_inverse (Ω : W ≃ₗ[R] V) (z : V) (x : R) (v : W) (S : I → W) :
    (jetIncrement Ω z).symm (x, v, S) =
      (x, Ω v + x • z, fun i => Ω (S i)) := rfl

theorem jetIncrement_translate (Ω : W ≃ₗ[R] V) (z : V)
    (θ : R × W × (I → W)) (ξ : R × V × (I → V)) :
    jetPeriod Ω (θ + jetIncrement Ω z ξ) = jetPeriod Ω θ + jetShear z ξ := by
  rw [map_add]
  exact congrArg (jetPeriod Ω θ + ·) ((jetPeriod Ω).apply_symm_apply (jetShear z ξ))

theorem jetTrueTranslation (x ξ₀ : R) (ξᵥ l : V) :
    ξᵥ - ξ₀ • l + (x + ξ₀) • l = ξᵥ + x • l := by
  rw [add_smul]
  abel

theorem jetTrueTranslation_exp {G : Type*} [AddCommGroup G]
    (exp : V →+ G) (T : G) (x ξ₀ : R) (ξᵥ l : V) :
    T + exp (ξᵥ - ξ₀ • l) + exp ((x + ξ₀) • l) = T + exp (x • l) + exp ξᵥ := by
  rw [add_assoc, ← map_add, jetTrueTranslation, map_add, add_comm (exp ξᵥ), ← add_assoc]

end Q484.Local
