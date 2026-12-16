import Q484.Signed.RationalAbscissa
import Q484.Signed.RationalVeloGroup
import Q484.Signed.BernardiChartPoint

namespace Q484.Signed
open Q484.Height WeierstrassCurve.Affine

theorem bernardi_short_x (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (K : Type*) [Field K] [CharZero K] (P : (W.map (Int.castRingHom ℚ)).Point) :
    sigmaPointX (bernardiShortPoint W hW K P) = (bernardiX P : K) := by
  cases P with
  | zero => change (0 : K) = ((0 : ℚ) : K); simp
  | some _ _ _ => rfl

theorem bernardi_short_injective (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (K : Type*) [Field K] [CharZero K] :
    Function.Injective (bernardiShortPoint W hW K) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => cases h
  | some x y hp =>
    cases Q with
    | zero => cases h
    | some u v hq =>
      simp only [bernardiShortPoint,Point.some.injEq] at h
      have hx : x = u := Rat.cast_injective h.1
      subst u
      have hy : y = v := add_right_cancel (Rat.cast_injective h.2)
      subst v
      rfl

theorem velo_rational_image {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W₀ V₀ : WeierstrassCurve.Affine ℚ} {W V : WeierstrassCurve.Affine K}
    (f₀ : W₀.Point →+ V₀.Point) (f : W.Point →+ V.Point) [Fintype f.ker]
    (i : W₀.Point → W.Point) (j : V₀.Point → V.Point) (hi : Function.Injective i)
    (xi : ∀ A, sigmaPointX (i A) = (bernardiX A : K))
    (xj : ∀ A, sigmaPointX (j A) = (bernardiX A : K))
    (comm : ∀ A, f (i A) = j (f₀ A))
    (P : W₀.Point) (hp : ∀ n : ℕ, 0 < n → n • P ≠ 0)
    (c l : K) (ev : ∀ A : W.Point, f A ≠ 0 →
      (veloA f.ker c).eval (sigmaPointX A) / (veloB f.ker l).eval (sigmaPointX A) =
        sigmaPointX (f A)) :
    Set.Infinite {x : ℚ | ∃ y : ℚ,
      (veloA f.ker c).eval (x : K) / (veloB f.ker l).eval (x : K) = (y : K)} := by
  have hk : Set.Finite (f.ker : Set W.Point) := Set.toFinite _
  have hs : Set.Finite (i ⁻¹' (f.ker : Set W.Point)) := hk.preimage hi.injOn
  apply (rational_abscissa W₀ P hp hs).mono
  rintro _ ⟨A,hA,rfl⟩
  have hn : f (i A) ≠ 0 := hA
  refine ⟨bernardiX (f₀ A),?_⟩
  rw [← xi,ev _ hn,comm,xj]

end Q484.Signed
