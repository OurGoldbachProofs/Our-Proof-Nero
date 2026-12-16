import Q473Plus.Volume.RationalFrames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)
    {K : Type} [Field K] [Algebra ℂ K] (u : ∀ i, R i →ₐ[ℂ] K)
    (w : I → Kˣ)

noncomputable def genericFrameMap (i : I) : R i →ₗ[ℂ] K :=
  (↑(w i) : K) • (u i).toLinearMap

noncomputable def sectionIdentification (i₀ : I)
    (meet : ∀ i, ∃ o, left o = i₀ ∧ right o = i)
    (inj : ∀ i, Function.Injective (u i))
    (b : ∀ o, T o →ₐ[ℂ] K) (faithful : ∀ o, Function.Injective (b o))
    (hF : ∀ o x, b o (F o x) = u (left o) x)
    (hG : ∀ o y, b o (G o y) = u (right o) y)
    (hw : ∀ o, (↑(w (left o)) : K) * b o (a o) = ↑(w (right o))) :
    frameSections left right F G a ≃ₗ[ℂ]
      ↥(⨅ i, LinearMap.range (genericFrameMap u w i)) := by
  apply rationalFrames left right F G a (genericFrameMap u w) i₀ meet
  · intro i x y h
    exact inj i (mul_left_cancel₀ (w i).ne_zero h)
  · intro o x y
    change F o x = ↑(a o) * G o y ↔
      (↑(w (left o)) : K) * u (left o) x = ↑(w (right o)) * u (right o) y
    rw [← (faithful o).eq_iff, hF, map_mul, hG, ← hw o, mul_assoc]
    exact ⟨fun h => congrArg ((↑(w (left o)) : K) * ·) h,
      fun h => mul_left_cancel₀ (w (left o)).ne_zero h⟩

end Q473Plus.Volume.Cartier
