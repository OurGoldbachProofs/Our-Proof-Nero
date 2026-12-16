import Q473Plus.Effect.Principal
import Q473Plus.Effect.Weil
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
open scoped Matrix
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem fine_points (hu : 0 < u)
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
    (num : ∀ s : PolarPrime P, ∀ U : invariantRing γ,
      ι U = s.p • actionMatrix (shearAction z.val s) →
      ∀ x, ρ U.val x = polarNum s.p s.a s.c Z x)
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
  choose B pull positive sym numer using fun s : PolarPrime P =>
    lift_criterion γ adj L hs ι inj lift invol tr pos z s
  choose U hU hB using numer
  choose T equiv pairing _clear using fun s : PolarPrime P =>
    weil_shear s Z hN hW σ hg α e ρ base standard weil (U s).val (B s).val
      (hB s) (num s _ (hU s))
  have ok (s : PolarPrime P) : Valid (B s) (α.trans (T s).symm) := by
    refine criterion _ _ (sym s) ?_ ?_ (pairing s)
    · rw [pull]
      exact principal_det rep act detadj z.val s
    · exact ⟨actionMatrix (shearAction z.val s),realization_det s z.val _ (act _),pull s⟩
  let point := fun s => code (B s) _ (ok s)
  refine ⟨point,geometric_match hu ρ ker (fun a => (σ a).prodCongr (σ a)) γ compat adj
    L ι integral invol z.val B pull tr positive T α equiv point ?_⟩
  exact fun s t => fine _ _ _ _ (ok s) (ok t)

end Q473Plus.Effect.Coleman

