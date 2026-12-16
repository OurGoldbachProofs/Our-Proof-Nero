import Q484.Height.RigidSection

namespace Q484.Height

variable {M T A Q : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup A]
    (i : M →+ T) (p : T →+ A) (inj : Function.Injective i)
    (exactness : ∀ y, p y = 0 → ∃ z, i z = y)
    (s : Q → A →+ T) (split : ∀ q a, p (s q a) = a)

theorem rigidValue_kernel (hker : ∀ z, p (i z) = 0) (z : M) (q : Q) :
    rigidValue i p inj exactness s split (i z) q = z := by
  apply inj
  rw [rigidValue_spec, hker, map_zero, sub_zero]

variable {Γ : Type*} [Monoid Γ] [DistribMulAction Γ M] [DistribMulAction Γ T]
    [DistribMulAction Γ A] [MulAction Γ Q]
    (hi : ∀ (g : Γ) z, i (g • z) = g • i z)
    (hp : ∀ (g : Γ) y, p (g • y) = g • p y)
    (hs : ∀ (g : Γ) q a, s (g • q) (g • a) = g • s q a)

include hi hp hs

theorem rigidValue_smul (g : Γ) (y : T) (q : Q) :
    rigidValue i p inj exactness s split (g • y) (g • q) =
      g • rigidValue i p inj exactness s split y q := by
  apply inj
  rw [hi, rigidValue_spec, rigidValue_spec, hp, hs, smul_sub]

theorem rigidValue_transport (q : Q) (d : Γ → A → M)
    (shift : ∀ g a, s (g • q) a - s q a = i (d g a)) (g : Γ) (y : T) :
    rigidValue i p inj exactness s split (g • y) q =
      g • rigidValue i p inj exactness s split y q + d g (p (g • y)) := by
  have h := rigidValue_shift i p inj exactness s split q (g • q) (d g) (shift g) (g • y)
  rw [rigidValue_smul i p inj exactness s split hi hp hs] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end Q484.Height
