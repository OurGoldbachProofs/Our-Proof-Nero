import Q473Plus.Effect.FiniteReduction

namespace Q473Plus.Effect.BasisCertificate

open Matrix FiniteReduction

variable {r a : ℕ} [NeZero a]

def lift (H : AddSubgroup (Fin r → ZMod a)) : AddSubgroup (Fin r → ℤ) :=
  H.comap (reduce a (AddEquiv.refl _))

theorem contains (H : AddSubgroup (Fin r → ZMod a)) (v : Fin r → ℤ) :
    a • v ∈ lift H := by
  change reduce a (AddEquiv.refl _) (a • v) ∈ H
  have h : reduce a (AddEquiv.refl _) (a • v) = 0 := by
    ext i
    change ((a • v) i : ZMod a) = 0
    rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [h]
  exact H.zero_mem

def scale (H : AddSubgroup (Fin r → ZMod a)) : (Fin r → ℤ) →ₗ[ℤ] lift H where
  toFun v := ⟨a • v, contains H v⟩
  map_add' v w := Subtype.ext (smul_add a v w)
  map_smul' c v := Subtype.ext (smul_comm a c v)

theorem scale_inj (H : AddSubgroup (Fin r → ZMod a)) :
    Function.Injective (scale H) := by
  intro x y h
  have he : a • x = a • y := congrArg (fun z : lift H => z.val) h
  ext i
  have hi := congrFun he i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne a) hi

theorem coordinates (H : AddSubgroup (Fin r → ZMod a)) :
    Nonempty (lift H ≃ₗ[ℤ] (Fin r → ℤ)) := by
  let inc := (lift H).subtype.toIntLinearMap
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext h
  letI : Module.Finite ℤ (lift H) := Module.Finite.of_injective inc inj
  letI : Module.Free ℤ (lift H) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective inc inj).symm
  have hr : Module.finrank ℤ (lift H) = r := by
    have h₁ := LinearMap.finrank_le_finrank_of_injective inj
    have h₂ := LinearMap.finrank_le_finrank_of_injective (scale_inj H)
    simpa using le_antisymm h₁ h₂
  exact ⟨(Module.finBasisOfFinrankEq ℤ _ hr).equivFun⟩

def Valid (s : Finset (Fin r → ZMod a)) (B C : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  B * C = a • (1 : Matrix (Fin r) (Fin r) ℤ) ∧
  C * B = a • (1 : Matrix (Fin r) (Fin r) ℤ) ∧
  ∀ z : Fin r → ZMod a, z ∈ s ↔ action a C z = 0

instance (s : Finset (Fin r → ZMod a)) (B C : Matrix (Fin r) (Fin r) ℤ) :
    Decidable (Valid s B C) := by unfold Valid; infer_instance

theorem mod_iff (C : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) :
    action a C (reduce a (AddEquiv.refl _) x) = 0 ↔ ∃ y, a • y = C *ᵥ x := by
  have he := compatible a (AddEquiv.refl (Fin r → ℤ)) C.mulVec C (fun _ => rfl) x
  rw [← he]
  refine ⟨kernel a (AddEquiv.refl _) _, ?_⟩
  rintro ⟨y, hy⟩
  change reduce a (AddEquiv.refl _) (C *ᵥ x) = 0
  rw [← hy]
  exact contains (⊥ : AddSubgroup (Fin r → ZMod a)) y

end Q473Plus.Effect.BasisCertificate
