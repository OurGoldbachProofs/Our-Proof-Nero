import Q473Plus.Effect.Principal
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {E Γ R V G : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [AddCommGroup G]
    [Ring E] {P : ℕ}

theorem reduce_numerator
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (z : R) (s : PolarPrime P) (v : Pairs V) :
    rep (s.p • actionMatrix (shearAction z s)) (pack v) =
      pack (polarNum s.p s.a s.c (skewModule z) v) := by
  have h : rep (actionMatrix (shearAction z s)) (pack v) = homologyAction z s (pack v) := by
    funext i
    rw [act, realization]
  rw [map_nsmul]
  change s.p • rep (actionMatrix (shearAction z s)) (pack v) = _
  rw [h]
  change s.p • pack (polarT s.prime.ne_zero s.a s.c (skewModule z) (pack.symm (pack v))) = _
  rw [LinearEquiv.symm_apply_apply, ← map_nsmul, polarT_clear]

theorem betti_reduction (γ : Γ → E ≃+* E)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (ρ : E →+* AddMonoid.End (G × G)) (z : R) (Z : G →+ G)
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ v x, (v,x) ∈ D → (skewModule z v,Z x) ∈ D)
    (compat : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (s : PolarPrime P) (U : invariantRing γ)
    (hU : ι U = s.p • actionMatrix (shearAction z s)) (x : G × G) :
    ρ U.val x = polarNum s.p s.a s.c Z x := by
  obtain ⟨v,hv⟩ := onto x.1
  obtain ⟨w,hw⟩ := onto x.2
  have h := compat U (v,w) x hv hw
  rw [hU,reduce_numerator rep act,LinearEquiv.symm_apply_apply] at h
  have q := D.add_mem (hz v x.1 hv) (D.nsmul_mem hw (s.p^2))
  have a := D.add_mem hv (D.zsmul_mem q s.c)
  have b := D.add_mem q (D.zsmul_mem a s.a)
  exact Prod.ext (single _ _ _ h.1 a) (single _ _ _ h.2 b)

end Q473Plus.Effect.Coleman
