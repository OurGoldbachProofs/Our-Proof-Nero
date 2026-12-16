import Q484.AddGraph.ChartGen
import Q484.AddChange.Pivot

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.AddChange
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {I K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

private theorem descend {B : Type} [CommRing B] [Algebra K B]
    (z : I → B) (hz : Function.Surjective (aeval (R := K) z))
    (p : I → R) (h : ∀ q : MvPolynomial I K, aeval z q = 0 → aeval p q = 0) :
    ∃ g : B →ₐ[K] R, ∀ j, g (z j) = p j := by
  have hsurj := hz
  choose r hr using hsurj
  let u : B → R := fun b => aeval p (r b)
  have hu (q : MvPolynomial I K) : u (aeval z q) = aeval p q := by
    apply sub_eq_zero.mp
    unfold u
    rw [← map_sub]
    apply h
    rw [map_sub, hr, sub_self]
  refine ⟨{ toFun := u
            map_zero' := by simpa using hu 0
            map_one' := by simpa using hu 1
            map_add' := by
              intro a b
              obtain ⟨q,rfl⟩ := hz a
              obtain ⟨s,rfl⟩ := hz b
              rw [← map_add, hu, hu, hu, map_add]
            map_mul' := by
              intro a b
              obtain ⟨q,rfl⟩ := hz a
              obtain ⟨s,rfl⟩ := hz b
              rw [← map_mul, hu, hu, hu, map_mul]
            commutes' := fun a => by simpa using hu (C a) }, ?_⟩
  intro j
  change u (z j) = p j
  simpa using hu (X j)

variable {A : AbelianVariety K} (e : A.variety.left ⟶ space I K)
  [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom) (i : I)

def shiftGen (j : I) : Γ(A.variety.left, e ⁻¹ᵁ U K i) :=
  e.app (U K i) (sectionEquiv K i (ratio K i j))

def ShiftRel (p : I → R) : Prop :=
  ∀ q : MvPolynomial I K, aeval (shiftGen (A := A) e i) q = 0 → aeval p q = 0

variable (p : I → R) (hp : ShiftRel (A := A) e i p)

def shiftAlg : Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] R :=
  (descend (shiftGen (A := A) e i) (chartGen A.variety e he i) p hp).choose

theorem shiftAlg_gen (j : I) : shiftAlg e he i p hp (shiftGen (A := A) e i j) = p j :=
  (descend (shiftGen (A := A) e i) (chartGen A.variety e he i) p hp).choose_spec j

def shiftChart : Spec (.of R) ⟶ A.variety.left :=
  Spec.map (CommRingCat.ofHom (shiftAlg e he i p hp).toRingHom) ≫
    ((affine_U K i).preimage e).fromSpec

theorem shiftChart_over : shiftChart e he i p hp ≫ A.variety.hom =
    Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [shiftChart, Category.assoc, sectionAlgebra_fromSpec (A := A.variety), ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (shiftAlg e he i p hp).commutes))

private theorem shiftChart_base (φ : R →ₐ[K] S)
    (g : Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] S)
    (h : ∀ j, φ (p j) = g (shiftGen (A := A) e i j)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ shiftChart e he i p hp =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ((affine_U K i).preimage e).fromSpec := by
  have hc : (φ.comp (shiftAlg e he i p hp)).comp (aeval (shiftGen (A := A) e i)) =
      g.comp (aeval (shiftGen (A := A) e i)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X, shiftAlg_gen, h]
  have hg : φ.comp (shiftAlg e he i p hp) = g := by
    ext b
    obtain ⟨q,hq⟩ := chartGen A.variety e he i b
    rw [← hq]
    exact DFunLike.congr_fun hc q
  rw [shiftChart, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (φ.comp (shiftAlg e he i p hp)).toRingHom) ≫ _ = _
  rw [hg]

theorem shiftChart_natural (φ : R →ₐ[K] S) (q : I → S) (hq : ShiftRel (A := A) e i q)
    (h : ∀ j, φ (p j) = q j) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ shiftChart e he i p hp =
      shiftChart e he i q hq :=
  shiftChart_base e he i p hp φ (shiftAlg e he i q hq)
    (fun j => (h j).trans (shiftAlg_gen e he i q hq j).symm)

variable {F : Type} [Field F] [Algebra K F]

theorem shiftChart_eval (φ : R →ₐ[K] F) (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (h : ∀ j, φ (p j) = pivotRatios e i y hy j) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ shiftChart e he i p hp = y.toMul.left :=
  (shiftChart_base e he i p hp φ (ambientEval _ y.toMul hy) h).trans
    (ambientEval_fromSpec _ y.toMul hy ((affine_U K i).preimage e))

theorem shiftChart_pivot (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (hr : ShiftRel (A := A) e i (pivotRatios e i y hy)) :
    shiftChart e he i (pivotRatios e i y hy) hr = y.toMul.left := by
  have h := shiftChart_eval e he i _ hr (AlgHom.id K F) y hy (fun _ => rfl)
  change Spec.map (𝟙 (CommRingCat.of F)) ≫ _ = _ at h
  rwa [Spec.map_id, Category.id_comp] at h

end
end Q484.Projection
