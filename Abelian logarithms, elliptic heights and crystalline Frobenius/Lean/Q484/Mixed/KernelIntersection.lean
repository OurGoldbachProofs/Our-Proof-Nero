import Q484.Mixed.Blocks
import Q484.Mixed.ToProper
import Q484.Mixed.FromProper
import Q484.Mixed.TorusExt
import Q484.Mixed.TorusEnd

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K} {T : Type} [Fintype T]
  {L : Type} [Field L] [Algebra K L]

theorem torus_one_over (x : T → Lˣ) :
    schemeTorusPoints K L T x ≫ torus_one_map K T = schemeTorusPoints K L T 1 := by
  let φ := (Algebra.ofId K (torusRing K T)).comp (torusPoint (K := K) (1 : T → Kˣ))
  have e : (torusPoint (K := K) x).comp φ = torusPoint (K := K) (1 : T → Lˣ) := by
    apply (torusRepresentable (K := K) («ι» := T) (L := L)).symm.injective
    funext i
    apply Units.ext
    change torusPoint (K := K) x (algebraMap K (torusRing K T)
      (torusPoint (K := K) (1 : T → Kˣ) (torusVariable (i,true)))) =
      torusPoint (K := K) (1 : T → Lˣ) (torusVariable (i,true))
    rw [AlgHom.commutes, torusPoint_var, torusPoint_var]
    simp
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (torusPoint (K := K) x).toRingHom) ≫
    Spec.map (CommRingCat.ofHom φ.toRingHom) = _
  rw [← Spec.map_comp]
  exact congrArg (fun h : torusRing K T →ₐ[K] L =>
    Spec.map (CommRingCat.ofHom h.toRingHom)) e

/-- CD (7.1). A K-endomorphism annihilating the marked point vanishes
on all geometric points. The two off-diagonal entries are eliminated
by properness and specialization before the diagonal entries are tested. -/
theorem kernel_intersection [AlgebraicGeometry.IsIntegral A.variety.left]
    (P : A.pointsOver K) (x : T → Kˣ)
    (dense : DenseRange (fun n : ℤ => (n • P).toMul.left (⊥ : PrimeSpectrum K)))
    (hind : ∀ z : T → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (f : BlockEnd A T)
    (kill : f.eval (L := K) (P, Additive.ofMul x) = 0)
    (q : productPoints A T L) : f.eval q = 0 := by
  have ha := fromProper_over_zero A T f.atorus (f.atMap K) (f.hat K)
  have ht := torus_to_proper A T f.ta (f.taMap K) (f.hta K)
    (f.taMap (FractionRing (PowerSeries K))) (f.hta _)
  have hP : f.aaMap K P = 0 := by
    have h : f.aaMap K P + f.taMap K (Additive.ofMul x) = 0 := congrArg Prod.fst kill
    simpa [ht] using h
  have hx : f.ttMap K x = 1 := by
    have h : f.atMap K P + Additive.ofMul (f.ttMap K x) = 0 := congrArg Prod.snd kill
    rw [ha, AddMonoidHom.zero_apply, zero_add] at h
    exact congrArg Additive.toMul h
  have eaa : f.aa = (0 : schemePoints A.variety A.variety).toMul := by
    apply denseExtOver _ _ (fun n : ℤ => (n • P).toMul)
      (fun _ => (⊥ : PrimeSpectrum K)) dense
    intro n
    rw [← f.haa, map_zsmul, hP, smul_zero, constant_zero_comp]
  have eta : f.ta = (0 : schemePoints A.variety (schemeTorus K T)).toMul := by
    apply torus_ext _ _ x hind
    intro n _
    refine (f.hta K (Additive.ofMul (x ^ n))).symm.trans ?_
    rw [ht, AddMonoidHom.zero_apply, constant_zero_comp]
  have ett := torus_end_constant f.tt (f.ttMap K) (f.htt K) x hind hx
  have aa : f.aaMap L q.1 = 0 := by
    apply Additive.toMul.injective
    rw [f.haa, eaa, constant_zero_comp]
  have ta : f.taMap L q.2 = 0 := by
    apply Additive.toMul.injective
    rw [f.hta, eta, constant_zero_comp]
  have tt : f.ttMap L q.2.toMul = 1 := by
    apply (schemeTorusPoints K L T).injective
    rw [← f.htt, ett, torus_one_over]
  unfold BlockEnd.eval
  rw [aa, ta, zero_add, fromProper_over_zero A T f.atorus (f.atMap L) (f.hat L),
    AddMonoidHom.zero_apply, zero_add, tt]
  rfl

end Q484.Mixed
