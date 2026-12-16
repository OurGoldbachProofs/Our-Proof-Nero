import Q473Plus.Effect.LevelShear
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {G H Γ W : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup W] {u P : ℕ}

theorem level_pairing (s : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3:ℕ)^u • x = 0) (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (σ : Γ → G ≃+ G) (hg : ∀ γ x, σ γ (Z x) = Z (σ γ x))
    (α : H ≃+ G × G) (e : H → H → W)
    (base pull : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = e x y)
    (compat : ∀ x y, base (polarNum s.p s.a s.c Z x) (polarNum s.p s.a s.c Z y) =
      (s.p^2 : ℕ) • pull x y) :
    ∃ T : G × G ≃+ G × G,
      (∀ γ x, ((σ γ).prodCongr (σ γ)) (T x) = T (((σ γ).prodCongr (σ γ)) x)) ∧
      (∀ x y, pull (T.symm (α x)) (T.symm (α y)) = e x y) ∧
      ∀ x, s.p • T x = polarNum s.p s.a s.c Z x := by
  obtain ⟨r,v,T,bez,ht,_,eq⟩ := level_shear s Z hN σ hg
  have clear (x : G × G) : s.p • T x = polarNum s.p s.a s.c Z x := by
    have aux (a : G × G) : s.p • r • a = a := by
      have hn : (3:ℤ)^u • a = 0 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          (show ((↑((3:ℕ)^u)):ℤ) • a = 0 by
            rw [Nat.cast_smul_eq_nsmul]
            exact Prod.ext (hN a.1) (hN a.2))
      have h := congrArg (fun n : ℤ => n • a) bez
      simpa only [add_zsmul, mul_zsmul, hn, zsmul_zero, add_zero, one_zsmul,
        natCast_zsmul, smul_comm r s.p] using h
    rw [ht, aux]
  refine ⟨T,eq,?_,clear⟩
  intro x y
  have h := compat (T.symm (α x)) (T.symm (α y))
  rw [← clear, ← clear, T.apply_symm_apply, T.apply_symm_apply, map_nsmul,
    map_nsmul base, AddMonoidHom.smul_apply, standard, ← mul_smul, ← pow_two] at h
  have cancel (a : W) : r • s.p • a = a := by
    have hn : (3:ℤ)^u • a = 0 := by
      have hh := hW a
      rw [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_pow, Nat.cast_ofNat] at hh
      exact hh
    have hh := congrArg (fun n : ℤ => n • a) bez
    simpa only [add_zsmul, mul_zsmul, hn, zsmul_zero, add_zero, one_zsmul,
      natCast_zsmul] using hh
  rw [pow_two, mul_smul, mul_smul] at h
  have hh := congrArg (fun a : W => r • r • a) h.symm
  simpa only [cancel] using hh

end Q473Plus.Effect.Coleman

