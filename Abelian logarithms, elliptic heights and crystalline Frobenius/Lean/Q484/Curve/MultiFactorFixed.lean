import Q484.Rank.FamilyGeometry
import Q484.Rank.ComplementMultiple
import Q484.Geometry.Milne
import Q484.Curve.ProjectionAverage

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

variable {K : Type} [Field K] [IsAlgClosed K]

set_option maxHeartbeats 1200000 in
theorem cyclicDense_of_fixed_separation (P : AbelianVariety K) (x : P.points)
    (G : Type*) [Group G] [DistribMulAction G P.points]
    (fix : ∀ σ : G, σ • x = x)
    (cont : ∀ σ : G, Continuous (fun t : P.points => σ • t))
    (orbit : ∀ (f : P.variety ⟶ P.variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints P P f))).Finite ∧
      ∀ σ : G, ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g),
        mapPoints P P g = conjugateAdd σ (mapPoints P P f))
    (ff : P.MilneFiniteFlat)
    (polar : ∀ (B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (sep : ∀ (f g : P.variety ⟶ P.variety) [IsMonHom f] [IsMonHom g],
      (∀ σ : G, ∀ t, mapPoints P P f (σ • t) = σ • mapPoints P P f t) →
      (∀ σ : G, ∀ t, mapPoints P P g (σ • t) = σ • mapPoints P P g t) →
      ∀ a : ℕ, 0 < a →
      (a • x).toMul ≫ f = (a • x).toMul ≫ g → ∀ y : P.points, y.toMul ≫ f = y.toMul ≫ g) :
    P.cyclicDense x := by
  obtain ⟨B,i,hi,hc,hr⟩ := cyclic_component P x
  obtain ⟨a,y,ha,hy,_⟩ := component_variety_dense P B i x hr
  obtain ⟨T,φ,hφ,hfin,hsur,het⟩ := polar B i hc
  obtain ⟨g,m,hg,hm,he⟩ := complement_multiple B P T i φ
  let q := B.trivialExtension.pointMap P.trivialExtension i
  have hq (z : B.points) : (q z).toMul ≫ g ≫ i = (q z).toMul ≫ P.multiplication m := by
    rw [P.multiplication_apply, ← map_zsmul]
    change (z.toMul ≫ i) ≫ g ≫ i = (m • z).toMul ≫ i
    rw [Category.assoc, ← Category.assoc i g i, he, ← Category.assoc, B.multiplication_apply]
  have stable : ∀ σ : G, ∀ t ∈ q.range, σ • t ∈ q.range := by
    intro σ
    let e : P.points ≃+ P.points :=
      { toFun := fun t => σ • t
        invFun := fun t => σ⁻¹ • t
        left_inv := inv_smul_smul σ
        right_inv := smul_inv_smul σ
        map_add' := smul_add σ }
    change q.range = _ at hr
    rw [hr]
    exact component_zmultiples_stable (pointTranslation_continuous P.variety)
      (pointNegation_continuous P.variety) x e (cont σ) (fix σ)
  obtain ⟨k,hk,n,hn,eqv,img,res⟩ := projectionAverage P G q.range stable (g ≫ i) m hm
    (fun t => ⟨Additive.ofMul (t.toMul ≫ g),congrArg Additive.ofMul (Category.assoc t.toMul g i)⟩)
    (by
      rintro _ ⟨z,rfl⟩
      apply Additive.toMul.injective
      exact (hq z).trans (P.multiplication_apply m (q z)))
    (orbit (g ≫ i)).1 (orbit (g ≫ i)).2
  have hmul : IsMonHom (P.multiplication n) := by
    apply isMonHom_of_additive
    intro U u v
    rw [P.multiplication_apply, P.multiplication_apply, P.multiplication_apply, smul_add]
    rfl
  have hmule (t : P.points) : mapPoints P P (P.multiplication n) t = n • t :=
    congrArg Additive.ofMul (P.multiplication_apply n t)
  have hall := sep k (P.multiplication n) eqv
    (by intro σ t; rw [hmule,hmule,smul_comm]) a ha
    (congrArg Additive.toMul ((res _ ⟨y,hy⟩).trans (hmule _).symm))
  obtain ⟨hfin',hflat⟩ := ff n.natAbs (Int.natAbs_pos.mpr hn)
  have := P.finite_flat_onto (P.multiplication n.natAbs).left
  have hs := P.multiplication_surjective n.natAbs
  have hrange (z : P.points) : n • z ∈ q.range := by
    rw [← hmule, ← show mapPoints P P k z = mapPoints P P (P.multiplication n) z from
      congrArg Additive.ofMul (hall z)]
    exact img z
  intro z
  obtain ⟨u,hu⟩ := hs z
  have hz : z ∈ q.range := by
    change n.natAbs • u = z at hu
    rw [← hu, ← natCast_zsmul, Int.natCast_natAbs]
    rcases abs_choice n with h | h
    · rw [h]; exact hrange u
    · rw [h, neg_smul]; exact q.range.neg_mem (hrange u)
  change z ∈ (B.trivialExtension.pointMap P.trivialExtension i).range at hz
  rw [hr] at hz
  obtain ⟨w,_,hw⟩ := hz
  rw [← hw]
  exact w.property

end
end Q484.Curve
