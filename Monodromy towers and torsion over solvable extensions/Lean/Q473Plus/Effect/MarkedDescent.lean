import Q473Plus.Effect.LevelShear
namespace Q473Plus.Effect.Coleman
open Q473.Polar

variable {E G H Γ : Type*} [Ring E] [StarRing E] [AddCommGroup G] [AddCommGroup H]
  {u : ℕ}

def leftIso (f : Eˣ) : E ≃+ E where
  toFun x := (f:E)*x
  invFun x := (↑(f⁻¹):E)*x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' _ _ := mul_add _ _ _

theorem marked_fixed (hu : 0 < u)
    (ρ : E →+* AddMonoid.End G) (ker : ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x = σ a (ρ f ((σ a).symm x)))
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (A B : E) (ha : ∀ a, γ a A = A) (hb : ∀ a, γ a B = B)
    (tr : E →+ ℤ) (pos : ∀ x : E, x ≠ 0 → 0 < tr (star x * B * x))
    (Tp Tq : G ≃+ G) (α : H ≃+ G)
    (hp : ∀ a x, σ a (Tp x) = Tp (σ a x)) (hq : ∀ a x, σ a (Tq x) = Tq (σ a x))
    (f : Eˣ) (pol : star (f:E) * B * (f:E) = A)
    (mark : ∀ z, ρ (f:E) (Tp.symm (α z)) = Tq.symm (α z)) :
    ∀ a, γ a (f:E) = (f:E) := by
  intro a
  let g : Eˣ := Units.map (γ a).toRingHom.toMonoidHom f
  have hg : (g:E) = γ a (f:E) := rfl
  have pol' : star (g:E) * B * (g:E) = A := by
    have h := congrArg (γ a) pol
    rwa [map_mul, map_mul, adj, hb, ha, ← hg] at h
  have level : ρ (g:E) = ρ (f:E) := by
    ext x
    rw [hg, compat, polar_marked_equivariance (σ a) Tp Tq α (ρ (f:E)) mark (hp a) (hq a),
      AddEquiv.apply_symm_apply]
  let q : E → ℕ := fun x => (tr (star x * B * x)).toNat
  have nat (x : E) : (q x : ℤ) = tr (star x * B * x) := by
    apply Int.toNat_of_nonneg
    by_cases hx : x = 0
    · simp [hx]
    exact (pos x hx).le
  have zero (x : E) : q x = 0 ↔ x = 0 := by
    refine ⟨fun h => by
      by_contra hn
      have h' := nat x
      rw [h] at h'
      exact (pos x hn).ne (by simpa using h'), fun h => by simp [q,h]⟩
  have par (x y : E) : q (x+y) + q (x-y) = 2*q x + 2*q y := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, nat, star_add, star_sub,
      add_mul, sub_mul, mul_add, mul_sub, map_add, map_sub]
    ring
  have iso (x : E) : q (leftIso g x) = q (leftIso f x) := by
    apply Nat.cast_injective (R := ℤ)
    rw [nat, nat]
    change tr (star ((g:E)*x) * B * ((g:E)*x)) = tr (star ((f:E)*x) * B * ((f:E)*x))
    have factor (y : E) : star (y*x) * B * (y*x) = star x * (star y * B * y) * x := by
      simp only [star_mul, mul_assoc]
    rw [factor, factor, pol, pol']
 
  have e := polar_isometry_of_level_eq hu ρ.toAddMonoidHom ker q zero par
    (leftIso f) (leftIso g) iso (fun x => by
      change ρ ((g:E)*x) = ρ ((f:E)*x)
      rw [map_mul, map_mul, level])
  have h := DFunLike.congr_fun e (1:E)
  change (g:E)*1 = (f:E)*1 at h
  simpa only [hg,mul_one] using h

end Q473Plus.Effect.Coleman


