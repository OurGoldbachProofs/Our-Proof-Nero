import Q484.Geometry.UniversalStatement
import Q484.Local.DualTranslate

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] {I : Type}

abbrev kernelInfRing (K I : Type) [Field K] := TrivSqZeroExt K (Module.Dual K (I → K))

def kernelSpecialize (c : I → K) : kernelInfRing K I →+* DualNumber K :=
  (TrivSqZeroExt.map (Module.Dual.eval K (I → K) c)).toRingHom

theorem kernelSpecialize_snd (c : I → K) (v : kernelInfRing K I) :
    (kernelSpecialize c v).snd = v.snd c :=
  TrivSqZeroExt.snd_map (Module.Dual.eval K (I → K) c) v

theorem kernelSpecialize_var (c : I → K) (i : I) :
    kernelSpecialize c (TrivSqZeroExt.inr (LinearMap.proj i)) = TrivSqZeroExt.inr (c i) :=
  TrivSqZeroExt.map_inr (Module.Dual.eval K (I → K) c) (LinearMap.proj i)

private theorem spec_factor_local {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}}
    (z : Spec (.of R) ⟶ X) (x : X) (hx : z (IsLocalRing.closedPoint R) = x) :
    ∃ φ : X.presheaf.stalk x ⟶ CommRingCat.of R, Spec.map φ ≫ X.fromSpecStalk x = z := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo z, Scheme.Spec_stalkClosedPointTo_fromSpecStalk z⟩

theorem kernelInf_factor {Y : Over (Spec (.of K))} (e : fieldSource K ⟶ Y)
    (z : Spec (.of (kernelInfRing K I)) ⟶ Y.left)
    (h : dualZeroSection K ≫ Spec.map (CommRingCat.ofHom (kernelSpecialize (0 : I → K))) ≫ z =
      e.left) :
    ∃ φ : Lie.localRing Y e ⟶ CommRingCat.of (kernelInfRing K I),
      Spec.map φ ≫ Y.left.fromSpecStalk (pointSupport Y e) = z := by
  let R := kernelInfRing K I
  have : IsLocalRing R := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro a b
    intro hab
    have hs : IsUnit (a.fst + b.fst) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hab
    by_cases ha : a.fst = 0
    · rw [ha, zero_add] at hs
      exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hs)
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ha))
  let φ : R →+* K := (TrivSqZeroExt.fstHom K K (Module.Dual K (I → K))).toRingHom
  have : IsLocalHom φ := IsLocalHom.of_surjective φ
    (fun k => ⟨TrivSqZeroExt.inl k, rfl⟩)
  have hh : Spec.map (CommRingCat.ofHom φ) ≫ z = e.left := by
    rw [← h, dualZeroSection, ← Spec.map_comp_assoc]
    congr 2
    ext a
    exact (TrivSqZeroExt.fst_map (Module.Dual.eval K (I → K) 0) a).symm
  apply spec_factor_local z
  have hp : PrimeSpectrum.comap φ (⊥ : PrimeSpectrum K) = IsLocalRing.closedPoint R := by
    rw [Subsingleton.elim (⊥ : PrimeSpectrum K) (IsLocalRing.closedPoint K)]
    exact IsLocalRing.comap_closedPoint φ
  rw [← hp]
  exact congrArg (fun f : Spec (.of K) ⟶ Y.left => f (⊥ : PrimeSpectrum K)) hh

end
end Q484.Rank

