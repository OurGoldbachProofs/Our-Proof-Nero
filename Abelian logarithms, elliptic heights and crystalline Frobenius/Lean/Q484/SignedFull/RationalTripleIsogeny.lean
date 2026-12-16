import Q484.SignedFull.RationalTripleSigned
import Q484.Signed.CMVeloSignedRegulator
namespace Q484.Signed

theorem rational_isogeny_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f g : V →ₗ[ℚ] W)
    (t : ℚ) (ht : t ≠ 0) (eq : ∀ v, g v = t • f v)
    (U : Submodule ℚ V) : U.map f = U.map g := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨t⁻¹ • v, U.smul_mem _ hv, ?_⟩
    rw [eq, map_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨t • v,U.smul_mem _ hv,by rw [map_smul,eq]⟩

theorem rational_isogeny_det {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [Field L] [CharZero L] (n : L) (hn : n ≠ 0) (F G : Matrix ι ι L)
    (r : ℚ) (hr : r ≠ 0)
    (eq : (r : L)^2 * F.det = n ^ Fintype.card ι * G.det) :
    F.det = 0 ↔ G.det = 0 := by
  have nr : (r : L) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hn)
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ nr)

end Q484.Signed
