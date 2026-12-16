import Q484.Curve.StollFieldAlgebra
import Q484.Curve.StollFieldTrdeg
import Q484.Curve.StollDualRing
import Q484.Curve.CurveConstants
import Q484.Geometry.EtaleSmooth
import Q484.Local.LieDimension
import Q484.Local.CotangentDimension
import Q484.Local.StalkBound

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Order TopologicalSpace Topology Module
open scoped ENat
attribute [local instance] sectionAlgebra Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {k : Type} [Field k]

private theorem liftSmoothTangent {R : Type} [CommRing R] [Algebra k R]
    [Algebra.FormallySmooth k R] [Module R k] [SMulCommClass k R k] [IsScalarTower k R k]
    (e : R →ₗ[R] k) (he : Function.Surjective e) (d : Derivation k R k) :
    ∃ D : Derivation k R R, ∀ r, e (D r) = d r := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property e d.liftKaehlerDifferential he
  refine ⟨l.compDer (KaehlerDifferential.D k R),fun r => ?_⟩
  exact (DFunLike.congr_fun hl (KaehlerDifferential.D k R r)).trans
    (Derivation.liftKaehlerDifferential_comp_D d r)

open TrivSqZeroExt in
private theorem liftFractionTangent {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (D : Derivation k R R) :
    ∃ E : Derivation k F F, ∀ r, E (algebraMap R F r) = algebraMap R F (D r) := by
  let b := (stollDualMap (algebraMap R F)).comp (stollDualLift D)
  letI : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  letI : Algebra R (DualNumber F) := b.toAlgebra
  let p : DualNumber F →ₐ[R] F :=
    { (fstHom F F F).toRingHom with commutes' := fun _ => rfl }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hn : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq F F⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R F) p hp hn
  have hs (x : F) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R F) p hp hn x
  have hb (r : R) : s (algebraMap R F r) = b r := s.commutes r
  have hc (c : k) : s (algebraMap k F c) = algebraMap k (DualNumber F) c := by
    rw [IsScalarTower.algebraMap_apply k R F,hb]
    exact (congrArg (stollDualMap (algebraMap R F)) (stollDualLift_algebraMap D c)).trans
      (stollDualMap_algebraMap (k := k) (algebraMap R F)
        (fun a => (IsScalarTower.algebraMap_apply k R F a).symm) c)
  let L : F →ₗ[k] F :=
    { toFun := fun x => (s x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (s (c • x)).snd = c • (s x).snd
        rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def,snd_smul] }
  have hL (x y : F) : L (x*y) = x • L y + y • L x := by
    change (s (x*y)).snd = x * (s y).snd + y * (s x).snd
    rw [map_mul,snd_mul,hs,hs]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd]
  exact ⟨Derivation.mk' L hL,fun r => congrArg TrivSqZeroExt.snd (hb r)⟩

private theorem smoothDerivationsBound [IsAlgClosed k] [CharZero k]
    (R F : Type) [CommRing R] [IsDomain R] [Field F]
    [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    [Algebra.FormallySmooth k R] [Module R k] [SMulCommClass k R k] [IsScalarTower k R k]
    (e : R →+* k) (he : Function.Surjective e) (sm : ∀ r a, r • a = e r * (a : k))
    (hk : Algebra.trdeg k F ≤ 1) :
    finrank k (Derivation k R k) ≤ 1 := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let q : R →ₗ[R] k :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun r s => by change e (r*s) = r • e s; rw [map_mul,sm] }
  by_cases hz : ∀ d : Derivation k R k, ∀ r : R, d r = 0
  · letI : Subsingleton (Derivation k R k) :=
      ⟨fun d d' => Derivation.ext fun r => (hz d r).trans (hz d' r).symm⟩
    exact le_trans (le_of_eq Module.finrank_zero_of_subsingleton) (Nat.zero_le _)
  push Not at hz
  obtain ⟨d,t,ht⟩ := hz
  obtain ⟨D,hD⟩ := liftSmoothTangent q he d
  obtain ⟨E,hE⟩ := liftFractionTangent (F := F) D
  let f : Derivation k R k →ₗ[k] k :=
    { toFun := fun d => d t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices Function.Injective f by
    simpa using LinearMap.finrank_le_finrank_of_injective this
  apply (injective_iff_map_eq_zero f).mpr
  intro d' hz'
  obtain ⟨D',hD'⟩ := liftSmoothTangent q he d'
  obtain ⟨E',hE'⟩ := liftFractionTangent (F := F) D'
  let H := E (algebraMap R F t) • E' - E' (algebraMap R F t) • E
  have hH : H = 0 := by
    by_contra h
    have h0 : H (algebraMap R F t) = 0 := by
      change E (algebraMap R F t) * E' (algebraMap R F t) - E' (algebraMap R F t) * E (algebraMap R F t) = 0
      exact sub_eq_zero.mpr (mul_comm _ _)
    obtain ⟨b,hb⟩ := curve_derivation_constants hk H h _ h0
    rw [IsScalarTower.algebraMap_apply k R F] at hb
    exact ht (by rw [IsFractionRing.injective R F hb,d.map_algebraMap])
  apply Derivation.ext
  intro r
  have eq : E (algebraMap R F t) * E' (algebraMap R F r) -
      E' (algebraMap R F t) * E (algebraMap R F r) = 0 :=
    show H (algebraMap R F r) = 0 from by rw [hH]; rfl
  rw [hE,hE',hE',hE,← map_mul,← map_mul,← map_sub] at eq
  have h := congrArg e (IsFractionRing.injective R F (eq.trans (map_zero _).symm))
  change ∀ a, e (D a) = d a at hD
  change ∀ a, e (D' a) = d' a at hD'
  change d' t = 0 at hz'
  rw [map_sub,map_mul,map_mul,hD,hD',hD',hD,hz',zero_mul,sub_zero,map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ht


variable [IsAlgClosed k] [CharZero k] (C : Over (Spec (.of k)))
    [IsIntegral C.left] [Smooth C.hom] [IsSeparated C.hom]

private theorem stollStalkSmooth (x : fieldSource k ⟶ C) (U : C.left.Opens)
    (hU : IsAffineOpen U) (hx : pointSupport C x ∈ U) :
    Algebra.FormallySmooth k (stollStalk C x) := by
  let z : U := ⟨pointSupport C x,hx⟩
  letI : Algebra Γ(C.left,U) (stollStalk C x) :=
    TopCat.Presheaf.algebra_section_stalk C.left.presheaf z
  letI : IsScalarTower k Γ(C.left,U) (stollStalk C x) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have hh : C.hom.appLE ⊤ U (by simp) ≫ C.left.presheaf.germ U (pointSupport C x) hx =
        C.hom.appTop ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial := by
      simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
      rfl
    exact (congrArg (fun u : Γ(Spec (.of k), ⊤) ⟶ Lie.localRing C x =>
      u ((Scheme.ΓSpecIso (.of k)).inv a)) hh).symm
  letI : Algebra.Smooth k Γ(C.left,U) :=
    affineSmooth C hU (sectionAlgebra_fromSpec (A := C) U hU)
  letI : IsLocalization.AtPrime (stollStalk C x) (hU.primeIdealOf z).asIdeal :=
    hU.isLocalization_stalk z
  letI : Algebra.FormallySmooth Γ(C.left,U) (stollStalk C x) :=
    .of_isLocalization (hU.primeIdealOf z).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(C.left,U) (stollStalk C x)

private theorem stollStalkPositive (hd : topologicalKrullDim C.left = 1)
    (x : fieldSource k ⟶ C) : ¬ ringKrullDim (stollStalk C x) ≤ 0 := by
  intro h
  have h₀ := h
  let P := (irreducibleSetEquivPoints (α := ↥C.left)).symm (pointSupport C x)
  let B : IrreducibleCloseds C.left :=
    ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  change ringKrullDim (C.left.presheaf.stalk (pointSupport C x)) ≤ 0 at h
  rw [ringKrullDim_stalk_eq_coheight,
    ← coheight_orderIso (irreducibleSetEquivPoints (α := ↥C.left)).symm (pointSupport C x)] at h
  have hm : coheight P = 0 := by
    apply le_antisymm _ bot_le
    exact_mod_cast h
  have hcl : IsClosed ({pointSupport C x} : Set C.left) :=
    show pointSupport C x ∈ closedPoints C.left from
      (stoll_support_range C) ▸ Set.mem_range_self x
  have all (y : C.left) : y = pointSupport C x := by
    have hy : y ∈ closure ({pointSupport C x} : Set C.left) :=
      (coheight_eq_zero.mp hm (show P ≤ B from fun _ _ => Set.mem_univ _)) (Set.mem_univ y)
    rw [hcl.closure_eq] at hy
    exact hy
  have hh : topologicalKrullDim C.left ≤ 0 := by
    apply stalkBound C
    intro y _
    rw [all y]
    exact h₀
  rw [hd] at hh
  exact (show (0 : WithBot ℕ∞) < 1 by norm_num).not_ge hh

theorem stollSmoothDVR (hd : topologicalKrullDim C.left = 1)
    (x : fieldSource k ⟶ C) : IsDiscreteValuationRing (stollStalk C x) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show pointSupport C x ∈ (⊤ : C.left.Opens) from trivial)
  letI : Nonempty U := ⟨⟨_,hx⟩⟩
  letI := stollFieldAlgebra C
  letI : ∀ y : fieldSource k ⟶ C, IsScalarTower k (stollStalk C y) C.left.functionField :=
    stollFieldTower C
  have hk := stollFieldTrdeg C hd.le U hU
  letI := stollStalkSmooth C x U hU hx
  have hl : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  letI : IsNoetherianRing (Lie.localRing C x) := by unfold Lie.localRing; infer_instance
  letI : IsScalarTower k (Lie.localRing C x) k := by
    constructor
    intro a b c
    change Lie.augmentation C x (a • b) * c = a * (Lie.augmentation C x b * c)
    rw [Algebra.smul_def,map_mul,show Lie.augmentation C x (algebraMap k (Lie.localRing C x) a) = a from
      Lie.augmentation_constants C x a,mul_assoc]
  have ht : finrank k (lieSpace C x) ≤ 1 :=
    smoothDerivationsBound (stollStalk C x) C.left.functionField (Lie.augmentation C x)
      (fun a => ⟨_,Lie.augmentation_constants C x a⟩) (fun _ _ => rfl) hk
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  refine le_antisymm ((cotangent_le_lie C x).trans ht) ?_
  by_contra! he
  have h := cotangentDimension (stollStalk C x)
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he),Nat.cast_zero] at h
  exact stollStalkPositive C hd x h

end
end Q484.Curve




