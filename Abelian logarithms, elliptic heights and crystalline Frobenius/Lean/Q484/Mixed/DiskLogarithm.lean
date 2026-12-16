import Q484.Mixed.PowerGraph
import Q484.Mixed.PowerDisk

namespace Q484.Mixed

theorem logarithm_of_disk {K F : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    (B : Type) [NontriviallyNormedField B] [CharZero B]
    [ProperSpace B] [NormedAlgebra B F] [IsScalarTower ℚ B F]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F) (D : AddSubgroup F) (E : D →+ Additive Fˣ)
    (hi : Function.Injective E) (hn : ∀ d, ‖((E d).toMul : F)‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (hs : ∀ y : F, ‖y - 1‖ < ε → ∃ d, ((E d).toMul : F) = y) :
    ∃! logp : Kˣ →* Multiplicative F, ∀ (x : Kˣ) (z : ℤ) (d : D),
      embed (x : K) = (p : F) ^ z * ((E d).toMul : F) →
      logp x = Multiplicative.ofAdd (d : F) := by
  let S := fun (x : Kˣ) (y : F) => ∃ (z : ℤ) (d : D), (d : F) = y ∧
    embed (x : K) = (p : F) ^ z * ((E d).toMul : F)
  have nz : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have mul : ∀ x y a b, S x a → S y b → S (x * y) (a + b) := by
    rintro x y a b ⟨z,d,rfl,hx⟩ ⟨w,e,rfl,hy⟩
    refine ⟨z+w,d+e,rfl,?_⟩
    rw [Units.val_mul, map_mul, hx, hy, zpow_add₀ nz, map_add]
    change _ = _ * (((E d).toMul : F) * ((E e).toMul : F))
    ring
  have cover : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ a, S (x ^ n) a := by
    intro x
    obtain ⟨m,hm,z,hz⟩ := powerDisk B hp hsmall embed x ε hε
    obtain ⟨d,hd⟩ := hs _ hz
    refine ⟨m,hm,d,z,d,rfl,?_⟩
    rw [Units.val_pow_eq_pow_val, map_pow, hd, mul_div_cancel₀ _ (zpow_ne_zero z nz)]
  have single : ∀ x a b, S x a → S x b → a = b := by
    rintro x a b ⟨z,d,rfl,hx⟩ ⟨w,e,rfl,hy⟩
    have h := hx.symm.trans hy
    have he := congrArg (fun t : F => Real.log ‖t‖) h
    simp only [norm_mul, norm_zpow, hn, mul_one, Real.log_zpow] at he
    have hw : z = w := by
      exact_mod_cast mul_right_cancel₀ (Real.log_neg (norm_pos_iff.mpr nz) hsmall).ne he
    subst w
    have heq : E d = E e := Additive.toMul.injective (Units.ext
      (mul_left_cancel₀ (zpow_ne_zero z nz) h))
    exact congrArg Subtype.val (hi heq)
  obtain ⟨f,hf,uniq⟩ := powerGraph S mul cover single
  refine ⟨f, fun x z d h => hf x d ⟨z,d,rfl,h⟩, ?_⟩
  intro g hg
  apply uniq
  rintro x a ⟨z,d,rfl,h⟩
  exact hg x z d h

end Q484.Mixed

