import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1500000

def traceDualBase (k : Type u) [Field k] : DualNumber k →+* k where
  toFun x := x.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem trace_kernel_dual_point {k D : Type u} [Field k] [CommRing D] [Algebra k D]
    {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (ι : Spec (.of D) ⟶ X) [Mono ι] (η : D →ₐ[k] k)
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (δ : X ⟶ X) (kernel : ι ≫ δ = ι ≫ b ≫ O)
    (tangent : ∀ P : Spec (.of (DualNumber k)) ⟶ X,
      P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
      P ≫ δ = P ≫ b ≫ O → P = P ≫ b ≫ O)
    (v : D →ₐ[k] DualNumber k) (hv : ∀ r, (v r).fst = η r) :
    v = (Algebra.ofId k (DualNumber k)).comp η := by
  let P := Spec.map (CommRingCat.ofHom v.toRingHom) ≫ ι
  have base : P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by
    unfold P
    rw [Category.assoc,hι,← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    · exact congrArg TrivSqZeroExt.fst (v.commutes r)
    · exact congrArg TrivSqZeroExt.snd (v.commutes r)
  have red : Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O := by
    have e : CommRingCat.ofHom v.toRingHom ≫ CommRingCat.ofHom (traceDualBase k) =
        CommRingCat.ofHom η.toRingHom := by
      ext r
      exact hv r
    unfold P
    rw [← Category.assoc,← Spec.map_comp,e,unit]
  have hp := tangent P base red (by unfold P; rw [Category.assoc,kernel,Category.assoc])
  have h : CommRingCat.ofHom v.toRingHom = CommRingCat.ofHom η.toRingHom ≫
      CommRingCat.ofHom (algebraMap k (DualNumber k)) := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [Spec.map_comp,Category.assoc,unit]
    rw [← Category.assoc,base] at hp
    exact hp
  exact AlgHom.ext fun r => ConcreteCategory.congr_hom h r

end Q484.Crystal

