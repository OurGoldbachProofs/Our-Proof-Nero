import Q473Plus.Effect.MIT04
import Mathlib

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set

namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {R S X : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
  [Algebra R S] [Module.Finite R S]

theorem finite_cover_zero (f : S) (hf : f ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ y : S →+* k, y f = 0 → y (algebraMap R S r) = 0 := by
  let I := Ideal.span ({f} : Set S)
  have hi : I ≠ ⊥ := by simpa [I] using hf
  have hu := Ideal.IsIntegral.under_ne_bot R hi
  obtain ⟨r, hr, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (show algebraMap R S r ∈ I from hr)
  refine ⟨r, hn, fun y hy => ?_⟩
  rw [ha, map_mul, hy, zero_mul]

theorem cover_non_dense (lang : Uniform) {N σ : ℕ} (hN : N ≤ σ)
    (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ)
    (Y : Set (Fin N → k)) (hy : CutOutInWeight σ Y) (hd : ∃ e, Dominates e Y)
    (q : MvPolynomial (Fin N) k →+* S) (ev : (Fin N → k) → S →+* k)
    (he : ∀ y ∈ Y, ∀ P, ev y (q P) = eval y P)
    (base : X → R →+* k) (Z : ℕ → Set X)
    (hz : ∀ r : R, r ≠ 0 → ∃ n, ∀ x, base x r = 0 → x ∈ Z n)
    (lift : X → Prop)
    (hl : ∀ x, lift x → ∃ y ∈ points (K : Set k) Y,
      ∀ r, ev y (algebraMap R S r) = base x r) :
    ∃ n, ∀ x, lift x → x ∈ Z n := by
  obtain ⟨P, _, ⟨u,hu,hP⟩, hp⟩ := lang k σ N hN t ht K hk Y hy hd
  have hn : q P ≠ 0 := by
    intro h
    apply hP
    rw [← he u hu, h, map_zero]
  obtain ⟨r,hr,hvan⟩ := finite_cover_zero (k := k) (R := R) (q P) hn
  obtain ⟨n,hZ⟩ := hz r hr
  refine ⟨n, fun x hx => hZ x ?_⟩
  obtain ⟨y,hy',he'⟩ := hl x hx
  rw [← he' r]
  exact hvan _ ((he y hy'.1 P).trans (hp y hy'))

end Q473Plus.Cad
