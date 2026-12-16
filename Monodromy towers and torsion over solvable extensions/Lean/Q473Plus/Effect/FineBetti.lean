import Q473Plus.Effect.FinePoints
import Q473Plus.Effect.BettiReduction
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
open scoped Matrix
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem fine_betti_points (hu : 0 < u)
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (tr : E →+ ℤ) (pos : ∀ y : E, y ≠ 0 → 0 < tr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, (3:ℕ)^u • x = 0) (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (e : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = e x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (z : L) (Z : G →+ G) (hg : ∀ a x, σ a (Z x) = Z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = e x y) → Valid B β)
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) :
    ∃ point : PolarPrime P → Y, ∀ s t, point s = point t →
      ∃ F J : Matrix (Fin 4) (Fin 4) R, F*J = 1 ∧ J*F = 1 ∧
      (∀ i j, F i j ∈ L) ∧ (∀ i j, J i j ∈ L) ∧
      Fᴴ * pullbackMatrix z.val t * F = pullbackMatrix z.val s := by
  exact fine_points hu ρ ker σ γ compat adj L hs ι inj lift integral invol tr pos rep act
    detadj hN hW α e base standard weil z Z hg
    (betti_reduction γ ι rep act ρ z.val Z D onto single hz compare) Valid criterion code fine

end Q473Plus.Effect.Coleman
