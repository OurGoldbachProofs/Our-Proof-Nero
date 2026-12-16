import Q484.Curve.StollSplit
import Q484.Curve.StollPolarImage
import Q484.Curve.StollSchemeGGK
import Q484.Curve.QuotientEvaluation
import Q484.Rank.SimpleKernel

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [IsAlgClosed F]

private theorem sigma_kernel_component (X Y : AbelianVariety F)
    (u : X.variety ⟶ Y.variety) [IsMonHom u] :
    ∃ (H : AbelianVariety F) (i : H.variety ⟶ X.variety) (_ : IsMonHom i)
      (_ : IsClosedImmersion i.left) (m : ℕ), 0 < m ∧
      (∀ z, mapPoints X Y u (mapPoints H X i z) = 0) ∧
      ∀ x, mapPoints X Y u x = 0 → ∃ z, mapPoints H X i z = m • x := by
  letI := stoll_points_t1 Y
  letI := X.noetherian_space
  letI : NoetherianSpace X.points := Topology.IsInducing.noetherianSpace
    (i := fun x : X.points => pointSupport X.variety x.toMul) ⟨rfl⟩
  let J := (mapPoints X Y u).ker
  let tr := pointTranslation_continuous X.variety
  let inv := pointNegation_continuous X.variety
  let C := componentIn J tr inv
  let D := identityComponentSubgroup (subgroup_translate J tr) (subgroup_invert J inv)
  have hc : Continuous (mapPoints X Y u) := pointZariski_continuous X.variety Y.variety u
  have hj : IsClosed (J : Set X.points) := isClosed_singleton.preimage hc
  have cl : IsClosed (C : Set X.points) :=
    hj.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have con : IsConnected (C : Set X.points) :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  obtain ⟨H,i,mi,ci,e⟩ := abelian_subgroup X C cl con
  change (mapPoints H X i).range = C at e
  letI : NoetherianSpace J := Topology.IsInducing.noetherianSpace (i := J.subtype) ⟨rfl⟩
  letI : Finite (J ⧸ D) :=
    finite_identityComponent_quotient (subgroup_translate J tr) (subgroup_invert J inv)
  refine ⟨H,i,mi,ci,Nat.card (J ⧸ D),Nat.card_pos,?_,?_⟩
  · intro z
    have h : mapPoints H X i z ∈ C := e ▸ (show mapPoints H X i z ∈ (mapPoints H X i).range from ⟨z,rfl⟩)
    obtain ⟨a,_,ha⟩ := h
    rw [← ha]
    exact a.property
  · intro x hx
    let y : J := ⟨x,hx⟩
    let q := QuotientAddGroup.mk' D
    have hz : q (Nat.card (J ⧸ D) • y) = 0 := by
      rw [map_nsmul]
      exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp (addOrderOf_dvd_natCard (q y))
    have hm : Nat.card (J ⧸ D) • y ∈ D := (QuotientAddGroup.eq_zero_iff _).mp hz
    have h : Nat.card (J ⧸ D) • x ∈ C := ⟨_,hm,rfl⟩
    rw [← e] at h
    exact h

theorem sigma_polar_complement (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (X Y : AbelianVariety F) (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (sur : Function.Surjective (mapPoints X Y u)) :
    ∃ (Z : AbelianVariety F) (j : Z.variety ⟶ X.variety) (_ : IsMonHom j),
      Function.Surjective (mapPoints Z Y (j ≫ u)) ∧ Finite (mapPoints Z Y (j ≫ u)).ker := by
  obtain ⟨H,i,mi,ci,m,hm,kill,lift⟩ := sigma_kernel_component X Y u
  obtain ⟨D,φ,mφ,fin,onto,et⟩ := polar X H i ci
  obtain ⟨n,g,_,hn,mg,hg,_,_⟩ := quotient_isogeny_inverse H D (i ≫ φ)
  let r := φ ≫ g
  have er : i ≫ r = H.multiplication n := (Category.assoc i φ g).symm.trans hg
  obtain ⟨d,md,dr,ed⟩ := stoll_split X H r i n er
  obtain ⟨Z,π,j,mπ,mj,cj,ft,sp,ej⟩ := stoll_image_factor X d
  have ejp (x : X.points) : mapPoints Z X j (mapPoints X Z π x) = mapPoints X X d x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ π) ≫ j = x.toMul ≫ d
    rw [Category.assoc,ej]
  have comp (z : Z.points) : mapPoints Z Y (j ≫ u) z = mapPoints X Y u (mapPoints Z X j z) :=
    congrArg Additive.ofMul (Category.assoc z.toMul j u).symm
  refine ⟨Z,j,mj,?_,?_⟩
  · intro y
    obtain ⟨hf,hflat⟩ := ff Y n hn
    have := Y.finite_flat_onto (Y.multiplication n).left
    obtain ⟨b,hb⟩ := Y.multiplication_surjective n y
    obtain ⟨x,hx⟩ := sur b
    refine ⟨mapPoints X Z π x,?_⟩
    rw [comp,ejp]
    have h := congrArg (mapPoints X Y u) (ed x)
    rw [map_add,kill,add_zero,map_nsmul,hx] at h
    exact h.trans hb
  · have zero (z : Z.points) : mapPoints X H r (mapPoints Z X j z) = 0 := by
      obtain ⟨x,rfl⟩ := quotient_points_surjective X Z π z
      rw [ejp]
      apply Additive.toMul.injective
      change (x.toMul ≫ d) ≫ r = 1
      rw [Category.assoc,dr,MonObj.comp_one]
    have ker (z : (mapPoints Z Y (j ≫ u)).ker) : (n*m) • z.val = 0 := by
      have h : mapPoints Z Y (j ≫ u) z.val = 0 := z.property
      rw [comp] at h
      obtain ⟨a,ha⟩ := lift _ h
      have eq : mapPoints X H r (mapPoints H X i a) = n • a := by
        apply Additive.toMul.injective
        change (a.toMul ≫ i) ≫ r = _
        rw [Category.assoc,er,H.multiplication_apply,natCast_zsmul]
      rw [ha,map_nsmul,zero,smul_zero] at eq
      have he : mapPoints Z X j ((n*m) • z.val) = mapPoints Z X j 0 := by
        rw [mul_smul,map_nsmul,map_nsmul,← ha,← map_nsmul,← eq,map_zero,map_zero]
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      apply (cancel_mono j.left).mp
      exact congrArg (fun z : X.points => z.toMul.left) he
    obtain ⟨hf,_⟩ := ff Z (n*m) (Nat.mul_pos hn hm)
    have : IsMonHom (Z.multiplication (n*m : ℕ)) := by
      apply isMonHom_of_additive
      intro T x y
      rw [Z.multiplication_apply,Z.multiplication_apply,Z.multiplication_apply,smul_add]
      rfl
    letI := mapPoints_finite_ker Z Z (Z.multiplication (n*m : ℕ))
    have sub : (mapPoints Z Y (j ≫ u)).ker ≤ (mapPoints Z Z (Z.multiplication (n*m : ℕ))).ker := by
      intro z hz
      apply AddMonoidHom.mem_ker.mpr
      apply Additive.toMul.injective
      change z.toMul ≫ Z.multiplication (n*m : ℕ) = _
      rw [Z.multiplication_apply,natCast_zsmul]
      exact congrArg Additive.toMul (ker ⟨z,hz⟩)
    exact Finite.of_injective (fun z : (mapPoints Z Y (j ≫ u)).ker =>
      (⟨z.val, sub z.property⟩ : (mapPoints Z Z (Z.multiplication (n*m : ℕ))).ker))
      (fun _ _ h => Subtype.ext (congrArg
        (fun z : (mapPoints Z Z (Z.multiplication (n*m : ℕ))).ker => z.val) h))

end Q484.Curve
