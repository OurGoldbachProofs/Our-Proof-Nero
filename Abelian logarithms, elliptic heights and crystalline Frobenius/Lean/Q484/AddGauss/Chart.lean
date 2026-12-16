import Q484.TangentBase.Chart
import Q484.Geometry.AffineEval

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.TangentBase Q484.Spread
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} (U : A.left.Opens) {σ : Type*} (X : σ → Γ(A.left, U))

abbrev baseOpen : (ambientBase A L).left.Opens := baseProj A L ⁻¹ᵁ U
abbrev baseCoords (i : σ) : Γ((ambientBase A L).left, baseOpen L U) :=
  (baseProj A L).app U (X i)

theorem baseOpen_affine (hU : IsAffineOpen U) : IsAffineOpen (baseOpen L U) := by
  have hf : IsAffineHom (fieldSpecMap K L) := isAffineHom_of_isAffine _
  have : IsAffineHom (baseProj A L) := by
    unfold baseProj
    exact MorphismProperty.pullback_fst _ _ hf
  exact hU.preimage (baseProj A L)

theorem baseOpen_mem (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    pointSupport (ambientBase A L) (ambientBasePoint x) ∈ baseOpen L U ↔
      x.left (⊥ : PrimeSpectrum L) ∈ U := by
  change ((ambientBasePoint x).left ≫ pullback.fst A.hom (fieldSpecMap K L))
    (⊥ : PrimeSpectrum L) ∈ U ↔ _
  rw [ambientBasePoint_fst]
  rfl

theorem baseCoords_eval (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (hy : pointSupport (ambientBase A L) (ambientBasePoint x) ∈ baseOpen L U) (i : σ) :
    sectionValue (baseOpen L U) (baseCoords L U X i) (ambientBasePoint x).left hy =
      sectionValue U (X i) x.left hx := by
  refine (sectionValue_pull (baseProj A L) U (X i) (ambientBasePoint x).left hy).trans ?_
  have aux (z : Spec (.of L) ⟶ A.left) (hz : z = x.left)
      (hm : z (⊥ : PrimeSpectrum L) ∈ U) :
      sectionValue U (X i) z hm = sectionValue U (X i) x.left hx := by
    subst z
    rfl
  exact aux _ (ambientBasePoint_fst x) _

private theorem fullRange {R S : CommRingCat.{0}} (j : Spec R ⟶ A.left)
    (v : Spec S ⟶ (ambientBase A L).left) [IsOpenImmersion v]
    (hv : Set.range v = (baseProj A L) ⁻¹' Set.range j)
    (a : R ⟶ S) (b : CommRingCat.of L ⟶ S)
    (ha : Spec.map a ≫ j = v ≫ baseProj A L)
    (hb : Spec.map b = v ≫ (ambientBase A L).hom)
    (D : Subring S) (h₁ : ∀ r, a r ∈ D) (h₂ : ∀ l, b l ∈ D) (s : S) : s ∈ D := by
  let ι : CommRingCat.of D ⟶ S := CommRingCat.ofHom D.subtype
  let c := CommRingCat.ofHom (a.hom.codRestrict D h₁)
  let d := CommRingCat.ofHom (b.hom.codRestrict D h₂)
  have hc : c ≫ ι = a := by ext; rfl
  have hd : d ≫ ι = b := by ext; rfl
  have hc' : Spec.map ι ≫ Spec.map c ≫ j = v ≫ baseProj A L := by
    rw [← Category.assoc, ← Spec.map_comp, hc, ha]
  have hd' : Spec.map ι ≫ Spec.map d = v ≫ (ambientBase A L).hom := by
    rw [← Spec.map_comp, hd, hb]
  have hw : (Spec.map c ≫ j) ≫ A.hom = Spec.map d ≫ fieldSpecMap K L := by
    obtain ⟨m, hm⟩ := Spec.map_surjective ((Spec.map c ≫ j) ≫ A.hom)
    obtain ⟨n, hn⟩ := Spec.map_surjective (Spec.map d ≫ fieldSpecMap K L)
    have eq : m ≫ ι = n ≫ ι := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hm, hn, ← Category.assoc, hc',
        ← Category.assoc (Spec.map ι), hd', Category.assoc, Category.assoc]
      exact congrArg (fun t => v ≫ t) (pullback.condition (f := A.hom) (g := fieldSpecMap K L))
    have em : m = n := by
      ext k
      exact ConcreteCategory.congr_hom eq k
    exact hm.symm.trans (em ▸ hn)
  let w := pullback.lift _ _ hw
  have wf : w ≫ baseProj A L = Spec.map c ≫ j := pullback.lift_fst _ _ _
  have ws : w ≫ (ambientBase A L).hom = Spec.map d := pullback.lift_snd _ _ _
  have hr : Set.range w ⊆ Set.range v := by
    rw [hv]
    rintro _ ⟨z, rfl⟩
    exact ⟨Spec.map c z, congrArg (fun f : Spec (.of D) ⟶ A.left => f z) wf.symm⟩
  let t := IsOpenImmersion.lift v w hr
  have ht : t ≫ v = w := IsOpenImmersion.lift_fac _ _ _
  have hi : Spec.preimage t ≫ ι = 𝟙 S := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    apply (cancel_mono v).mp
    rw [Category.assoc, ht, Category.id_comp]
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (fun f => Spec.map ι ≫ f) wf).trans hc')
    · exact (Category.assoc _ _ _).trans ((congrArg (fun f => Spec.map ι ≫ f) ws).trans hd')
  have hs : ((Spec.preimage t).hom s : D).val = s := ConcreteCategory.congr_hom hi s
  exact hs ▸ ((Spec.preimage t).hom s).property

theorem baseCoords_surjective (hU : IsAffineOpen U)
    (hX : Function.Surjective (MvPolynomial.aeval (R := K) X)) :
    Function.Surjective (MvPolynomial.aeval (R := L) (baseCoords L U X)) := by
  let hV := baseOpen_affine L U hU
  let b := CommRingCat.ofHom (algebraMap L Γ((ambientBase A L).left, baseOpen L U))
  let a := (baseProj A L).app U
  have ha : Spec.map a ≫ hU.fromSpec = hV.fromSpec ≫ baseProj A L := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec (baseProj A L) hU hV le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  have hb : Spec.map b = hV.fromSpec ≫ (ambientBase A L).hom :=
    (sectionAlgebra_fromSpec (A := ambientBase A L) (baseOpen L U) hV).symm
  have hc : CommRingCat.ofHom (algebraMap K Γ(A.left, U)) ≫ a =
      CommRingCat.ofHom (algebraMap K L) ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← sectionAlgebra_fromSpec (A := A) U hU,
      ← Category.assoc, ha, hb, Category.assoc, Category.assoc]
    exact congrArg (fun t => hV.fromSpec ≫ t)
      (pullback.condition (f := A.hom) (g := fieldSpecMap K L))
  let D := (MvPolynomial.aeval (R := L) (baseCoords L U X)).range
  have h₂ (l : L) : b l ∈ D := D.algebraMap_mem l
  have h₁ (r : Γ(A.left, U)) : a r ∈ D := by
    obtain ⟨p, rfl⟩ := hX r
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C]
      have h : a (algebraMap K Γ(A.left, U) k) = b (algebraMap K L k) :=
        ConcreteCategory.congr_hom hc k
      rw [h]
      exact h₂ _
    | add p q hp hq => rw [map_add, map_add]; exact D.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact D.mul_mem hp ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  intro s
  exact fullRange L hU.fromSpec hV.fromSpec (by rw [hV.range_fromSpec, hU.range_fromSpec]; rfl)
    a b ha hb D.toSubring h₁ h₂ s

end
end Q484.AddGauss
