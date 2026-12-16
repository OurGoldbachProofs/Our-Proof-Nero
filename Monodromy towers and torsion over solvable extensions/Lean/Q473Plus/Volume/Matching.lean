import Q473Plus.Volume.CartierCover
import Q473Plus.Volume.Overlap

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, R i) (left right : O → I)
    {D : O → Type} [∀ o, CommRing (D o)] [∀ o, Algebra ℂ (D o)]
    (f : ∀ o, Fibre x (left o) →ₐ[ℂ] D o)
    (g : ∀ o, Fibre x (right o) →ₐ[ℂ] D o) (a : ∀ o, D o)

/-- Sections of the ample twist described by their compatible local
coefficients on the scheme-theoretic boundary. -/
def matchingSpace : Submodule ℂ (∀ i, Fibre x i) where
  carrier := {z | ∀ o, f o (z (left o)) = a o * g o (z (right o))}
  zero_mem' := by
    intro o
    simp
  add_mem' := by
    intro y z hy hz o
    simp only [Pi.add_apply, map_add, hy o, hz o, mul_add]
  smul_mem' := by
    intro c z hz o
    simp only [Pi.smul_apply, map_smul, hz o, mul_smul_comm]

variable [∀ i, IsDomain (R i)] {A : Type} [AddCommGroup A] [Module ℂ A]
    (chart : ∀ i, A →ₗ[ℂ] R i) (hx : ∀ i, x i ≠ 0)

theorem restriction_matches {T : O → Type} [∀ o, CommRing (T o)] [∀ o, IsDomain (T o)]
    (F : ∀ o, R (left o) →+* T o) (G : ∀ o, R (right o) →+* T o)
    (π : ∀ o, T o →+* D o)
    (hf : ∀ o z, f o (Ideal.Quotient.mk (Ideal.span ({x (left o)} : Set _)) z) =
      π o (F o z))
    (hg : ∀ o z, g o (Ideal.Quotient.mk (Ideal.span ({x (right o)} : Set _)) z) =
      π o (G o z))
    (u l ample : ∀ o, T o) (ha : ∀ o, π o (ample o) = a o)
    (hne : ∀ o, F o (x (left o)) ≠ 0)
    (heq : ∀ o, F o (x (left o)) = u o * G o (x (right o)))
    (hchart : ∀ o s, F o (chart (left o) s) = l o * G o (chart (right o) s))
    (j : ℕ) (b : ∀ i, R i)
    (hb : ∀ o, F o (b (left o)) * l o = ample o * G o (b (right o)) * u o ^ j)
    (s : globalVanishing chart x j) :
    restrictionTuple chart x hx j
      (fun i => Ideal.Quotient.mk (Ideal.span ({x i} : Set _)) (b i)) s ∈
        matchingSpace x left right f g a := by
  intro o
  let localS := fun i => Submodule.inclusion
    (iInf_le (fun k => vanishing (chart k) (x k) j) i) s
  let z := fun i => divide (chart i) (x i) (hx i) j (localS i)
  have h : F o (b (left o) * z (left o)) =
      ample o * G o (b (right o) * z (right o)) :=
    restriction_overlap (chart (left o)) (chart (right o)) _ _
      (hx (left o)) (hx (right o)) (F o) (G o) (u o) (l o) (ample o) j
      (localS (left o)) (localS (right o)) _ _ (hne o) (heq o) (hchart o s.val) (hb o)
  let q := fun i => Ideal.Quotient.mk (Ideal.span ({x i} : Set _))
  change f o (q (left o) (b (left o)) * q (left o) (z (left o))) =
    a o * g o (q (right o) (b (right o)) * q (right o) (z (right o)))
  rw [← map_mul, ← map_mul, hf, hg, h, map_mul, ha]

end Q473Plus.Volume.Cartier
