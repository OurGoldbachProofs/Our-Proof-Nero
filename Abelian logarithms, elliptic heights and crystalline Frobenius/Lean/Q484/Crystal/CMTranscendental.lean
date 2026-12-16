import Q484.Crystal.CMGraph
import Q484.Crystal.RatParameter

namespace Q484.Crystal
open Polynomial Module Filter
universe u

/-- Only fibrewise realizability is required at the CM points. The generic
endomorphism and its equation are specialized by the rational graph argument. -/
theorem scalar_of_transcendental_graph (k : Type u) [Field k] [IsAlgClosed k] [Infinite k]
    [DecidableEq k] {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Algebra k L]
   
    {ι R A : Type*} [Infinite ι] [DivisionRing R] [Algebra ℚ R] [Ring A]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t v, t ≠ v → ¬ Nonempty (K t ≃ₐ[ℚ] K v))
    (j : ι → k) (iso : ∀ t v, j t = j v → Nonempty (S t ≃ₐ[ℚ] S v))
    (O : ι → Type*) [∀ t, Ring (O t)] (r : ∀ t, O t →+* S t)
    (fiber : ∀ t, ∀ (T : WeierstrassCurve k) [T.IsElliptic], T.j = j t →
      ∃ act : O t →+* AddMonoid.End T.toAffine.Point, Function.Injective act ∧
        ∀ (P Q : Bool → MvPolynomial Bool k) (G : AddMonoid.End T.toAffine.Point),
          (∀ᶠ x in cofinite, onGraph T.toAffine P Q x (G x)) → G ∈ Set.range act)
    (W : WeierstrassCurve L) [W.IsElliptic] (hj : Transcendental k W.j)
    (generic : A →+* R) (act : A →+* AddMonoid.End W.toAffine.Point)
    (a : A) (b c : ℤ) (eq : a^2 + (b : A)*a + (c : A) = 0)
    (P Q : Bool → MvPolynomial Bool L)
    (good : ∀ᶠ x in cofinite, onGraph W.toAffine P Q x (act a x)) :
    ∃ q : ℚ, generic a = algebraMap ℚ R q := by
  obtain ⟨f, hf⟩ := ratParameter_hom W.j hj
  letI : Algebra (RatFunc k) L := f.toRingHom.toAlgebra
  letI : Algebra k[X] L :=
    (f.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  letI : IsScalarTower k[X] (RatFunc k) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hX : W.j = algebraMap k[X] L X := by
    change W.j = f (algebraMap k[X] (RatFunc k) X)
    rw [RatFunc.algebraMap_X, hf]
  exact scalar_of_quadratic_graph k K S i hi hk hne j iso O r fiber W hX
    generic act a b c eq P Q good

end Q484.Crystal
