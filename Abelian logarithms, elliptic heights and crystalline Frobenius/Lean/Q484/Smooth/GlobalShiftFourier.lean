import Q484.Smooth.SimplexFourier

namespace Q484.Smooth
noncomputable section

variable {G K : Type*} [Group G] [Field K] {d N : ℕ}
    (τ : K →+* ℂ) (χ : G → G →* Kˣ)
    (q : G → Fin d → ZMod N) (hqbij : Function.Bijective q)

def globalShiftChar (u : Fin d → ZMod N) : G →* Kˣ :=
  χ ((Equiv.ofBijective q hqbij).symm u)

def globalNegShiftChar (u : Fin d → ZMod N) : G →* Kˣ :=
  globalShiftChar χ q hqbij (-u)

include hqbij in
theorem simplexP_shift (hqmul : ∀ a b, q (a * b) = q a + q b)
    (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    {u : Fin d → ZMod N} {f f' : G} (hf : q f' = q f + u) (y : G) :
    simplexP τ χ y f' = τ (globalShiftChar χ q hqbij u y : K) * simplexP τ χ y f := by
  let e := Equiv.ofBijective q hqbij
  have hu : q (e.symm u) = u := e.apply_symm_apply u
  have he : f' = e.symm u * f := hqbij.injective (by rw [hf, hqmul, hu, add_comm])
  change τ (χ f' y : K) = τ (χ (e.symm u) y : K) * τ (χ f y : K)
  rw [he, hχ, MonoidHom.mul_apply, Units.val_mul, map_mul]

theorem simplexP_negShift (hqmul : ∀ a b, q (a * b) = q a + q b)
    (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    {u : Fin d → ZMod N} {f f' : G} (hf : q f' = q f - u) (y : G) :
    simplexP τ χ y f' = τ (globalNegShiftChar χ q hqbij u y : K) * simplexP τ χ y f :=
  simplexP_shift τ χ q hqbij hqmul hχ (u := -u) (f := f) (f' := f')
    (by rw [hf, sub_eq_add_neg]) y

theorem globalShiftChar_norm [Fintype G] (u : Fin d → ZMod N) (y : G) :
    ‖τ (globalShiftChar χ q hqbij u y : K)‖ = 1 :=
  simplexP_norm τ χ y ((Equiv.ofBijective q hqbij).symm u)

end
end Q484.Smooth
