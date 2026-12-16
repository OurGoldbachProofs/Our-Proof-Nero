import Q484.AddGraph.TensorPoint
import Q484.AddGraph.ClosedGen
import Q484.AddGraph.PullGlobal
import Q484.AddGraph.Equalizer
import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.AddGraph
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] (A : AbelianVariety K)
    (B : Fin 3 → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

abbrev factor (r : Fin 3) := Over.mk (chartBase K (B r))
abbrev productChart := Over.mk (chartBase K (Triple K B))

def proj (r : Fin 3) : productChart (K := K) B ⟶ factor (K := K) B r :=
  chartPull (incl (K := K) B r)

variable (f : ∀ r, factor (K := K) B r ⟶ A.variety)

structure Model where
  T : Over (Spec (.of K))
  m : T ⟶ productChart (K := K) B
  closed : IsClosedImmersion m.left
  eqn : m ≫ ((proj B 0 ≫ f 0) * (proj B 1 ≫ f 1)) = m ≫ (proj B 2 ≫ f 2)
  lift : ∀ (S : Over (Spec (.of K))) (a : S ⟶ productChart (K := K) B),
    a ≫ ((proj B 0 ≫ f 0) * (proj B 1 ≫ f 1)) = a ≫ (proj B 2 ≫ f 2) →
      ∃ g : S ⟶ T, g ≫ m = a

attribute [instance] Model.closed

theorem exists_model : Nonempty (Model A B f) := by
  obtain ⟨G, m, hc, he, hl⟩ := closed_equalizer
    ((proj B 0 ≫ f 0) * (proj B 1 ≫ f 1)) (proj B 2 ≫ f 2)
  exact ⟨⟨G, m, hc, he, hl⟩⟩

namespace Model
variable {A B f} (D : Model A B f)

def p (r : Fin 3) : D.T ⟶ factor (K := K) B r := D.m ≫ proj B r

theorem affine : IsAffine D.T.left := by
  have : IsAffine (productChart (K := K) B).left := by
    change IsAffine (Spec (.of (Triple K B)))
    infer_instance
  exact isAffine_of_isAffineHom D.m.left

theorem addition :
    Additive.ofMul (D.p 0 ≫ f 0) + Additive.ofMul (D.p 1 ≫ f 1) =
      Additive.ofMul (D.p 2 ≫ f 2) := by
  have h := D.eqn
  rw [MonObj.comp_mul] at h
  change (D.p 0 ≫ f 0) * (D.p 1 ≫ f 1) = D.p 2 ≫ f 2
  unfold p
  rw [Category.assoc, Category.assoc, Category.assoc]
  exact h

def coord (x : ∀ r, I → B r) (u : Fin 3 × I) : Γ(D.T.left, ⊤) :=
  (D.p u.1).left.appTop ((Scheme.ΓSpecIso (.of (B u.1))).inv (x u.1 u.2))

theorem generated (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r))) :
    Function.Surjective (MvPolynomial.aeval (R := K) (D.coord x)) := by
  have he : D.coord x = fun u =>
      D.m.left.appTop ((Scheme.ΓSpecIso (.of (Triple K B))).inv (X (K := K) B x u)) := by
    funext u
    exact pullGlobal D.T D.m.left (incl (K := K) B u.1) (x u.1 u.2)
  rw [he]
  exact closedGen D.T D.m.left (Over.w D.m) _ (aeval_X_surjective B x hx)

theorem liftPoints {L : Type} [Field L] [Algebra K L]
    (φ : ∀ r, B r →ₐ[K] L)
    (he : (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2) :
    ∃ g : Over.mk (fieldSpecMap K L) ⟶ D.T, ∀ r, g ≫ D.p r = chartPull (φ r) := by
  obtain ⟨ψ, hψ⟩ := tensorPoint B φ
  have hp (r : Fin 3) : chartPull ψ ≫ proj B r = chartPull (φ r) := hψ r
  obtain ⟨g, hg⟩ := D.lift _ (chartPull ψ) (by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, hp, hp, hp]
    exact he)
  refine ⟨g, fun r => ?_⟩
  rw [p, ← Category.assoc, hg, hp]

end Model
end
end Q484.AddGraph
