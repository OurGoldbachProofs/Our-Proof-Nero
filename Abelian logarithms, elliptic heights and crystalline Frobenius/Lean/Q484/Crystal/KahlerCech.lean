import Mathlib

namespace Q484.Crystal

variable {A M X Y Z : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

private theorem cech_clear (a : A) (f : M →ₗ[A] X) (g : M →ₗ[A] Y)
    (u : X →ₗ[A] Z) (v : Y →ₗ[A] Z)
    [IsLocalizedModule (.powers a) f] [IsLocalizedModule (.powers a) v]
    (sq : ∀ m, u (f m) = v (g m)) (x : X) (y : Y) (h : u x = v y) :
    ∃ (n : ℕ) (m : M), f m = a^n • x ∧ g m = a^n • y := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (.powers a) f x
  obtain ⟨_, i, rfl⟩ := s
  change a^i • x = f m at hs
  have he : v (g m) = v (a^i • y) := by rw [← sq, ← hs, map_smul, h, map_smul]
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) v).mp he
  change a^j • g m = a^j • a^i • y at hj
  exact ⟨j+i, a^j • m, by rw [map_smul, ← hs, pow_add, mul_smul],
    by rw [map_smul, hj, pow_add, mul_smul]⟩

private theorem cech_combine {a b : A} (hab : IsCoprime a b) {i j : ℕ}
    {c d : A} (h : c * a^i + d * b^j = 1) (x : M) :
    c • (a^i • x) + d • (b^j • x) = x := by
  rw [← mul_smul, ← mul_smul, ← add_smul, h, one_smul]

theorem module_cech (a b : A) (hab : IsCoprime a b)
    (f : M →ₗ[A] X) (g : M →ₗ[A] Y) (u : X →ₗ[A] Z) (v : Y →ₗ[A] Z)
    [IsLocalizedModule (.powers a) f] [IsLocalizedModule (.powers b) g]
    [IsLocalizedModule (.powers b) u] [IsLocalizedModule (.powers a) v]
    (sq : ∀ m, u (f m) = v (g m)) (x : X) (y : Y) (h : u x = v y) :
    ∃! m, f m = x ∧ g m = y := by
  obtain ⟨i,m,hm,hm'⟩ := cech_clear a f g u v sq x y h
  obtain ⟨j,n,hn,hn'⟩ := cech_clear b g f v u (fun t => (sq t).symm) y x h.symm
  obtain ⟨c,d,e⟩ := (show IsCoprime (a^i) (b^j) from hab.pow)
  have hx : f (c • m + d • n) = x := by
    rw [map_add,map_smul,map_smul,hm,hn',cech_combine hab e]
  have hy : g (c • m + d • n) = y := by
    rw [map_add,map_smul,map_smul,hm',hn,cech_combine hab e]
  refine ⟨_, ⟨hx,hy⟩, ?_⟩
  rintro t ⟨ht,ht'⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers a) f).mp (ht.trans hx.symm)
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers b) g).mp (ht'.trans hy.symm)
  obtain ⟨p,q,he⟩ := (show IsCoprime (a^k) (b^l) from hab.pow)
  simp only [Submonoid.smul_def] at hk hl
  exact (cech_combine hab he t).symm.trans
    ((congrArg₂ (· + ·) (congrArg (p • ·) hk) (congrArg (q • ·) hl)).trans
      (cech_combine hab he _))

open KaehlerDifferential

theorem kahler_cech (R : Type*) [CommRing R] [Algebra R A]
    (a b : A) (hab : IsCoprime a b)
    (f : Ω[A⁄R] →ₗ[A] X) (g : Ω[A⁄R] →ₗ[A] Y)
    (u : X →ₗ[A] Z) (v : Y →ₗ[A] Z)
    [IsLocalizedModule (.powers a) f] [IsLocalizedModule (.powers b) g]
    [IsLocalizedModule (.powers b) u] [IsLocalizedModule (.powers a) v]
    (sq : ∀ m, u (f m) = v (g m)) (x : X) (y : Y) (h : u x = v y) :
    ∃! m, f m = x ∧ g m = y :=
  module_cech a b hab f g u v sq x y h

end Q484.Crystal
