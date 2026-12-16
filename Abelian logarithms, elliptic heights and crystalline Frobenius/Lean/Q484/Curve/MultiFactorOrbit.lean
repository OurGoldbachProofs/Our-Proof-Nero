import Q484.Curve.MultiFactorFixedAxes

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (P : AbelianVariety K) (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))

private theorem mixedRow (B : AbelianVariety K) (f : J → (P.variety ⟶ B.variety))
    [∀ j, IsMonHom (f j)] :
    ∃ g : P.variety ⟶ B.variety, IsMonHom g ∧
      ∀ x : P.points, Additive.ofMul (x.toMul ≫ g) = ∑ j, mapPoints P B (f j) x := by
  have aux (s : Finset J) : IsMonHom (∏ j ∈ s, f j) ∧
      ∀ x : P.points, Additive.ofMul (x.toMul ≫ ∏ j ∈ s, f j) = ∑ j ∈ s, mapPoints P B (f j) x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      constructor
      · rw [CategoryTheory.Hom.one_def]
        infer_instance
      · intro x
        rw [MonObj.comp_one,Finset.sum_empty]
        rfl
    | @insert i s hi ih =>
      obtain ⟨hm,he⟩ := ih
      rw [Finset.prod_insert hi]
      constructor
      · rw [CategoryTheory.Hom.mul_def]
        infer_instance
      · intro x
        rw [MonObj.comp_mul,Finset.sum_insert hi,← he]
        rfl
  exact ⟨_,aux Finset.univ⟩

include h in
private theorem mixedAssemble (F : P.points →+ P.points)
    (f : ∀ i j, (A i).variety ⟶ (A j).variety) [∀ i j, IsMonHom (f i j)]
    (he : ∀ j x, geomPointHom P (A j) (π j) (F x) =
      ∑ i, mapPoints (A i) (A j) (f i j) (geomPointHom P (A i) (π i) x)) :
    ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g), mapPoints P P g = F := by
  choose d hd hd' using fun j => mixedRow P (A j) (fun i => π i ≫ f i j)
  let g : P.variety ⟶ P.variety := Fan.IsLimit.lift h d
  have hg (j : J) : g ≫ π j = d j := Fan.IsLimit.fac h d j
  have hm : IsMonHom g := by
    apply isMonHom_of_additive
    intro T x y
    apply Fan.IsLimit.hom_ext h
    intro j
    change ((x.toMul * y.toMul) ≫ g) ≫ π j = ((x.toMul ≫ g) * (y.toMul ≫ g)) ≫ π j
    rw [MonObj.mul_comp _ _ (π j), Category.assoc, Category.assoc, Category.assoc, hg, MonObj.mul_comp]
  refine ⟨g,hm,?_⟩
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  apply Fan.IsLimit.hom_ext h
  intro j
  change (x.toMul ≫ g) ≫ π j = (F x).toMul ≫ π j
  rw [Category.assoc,hg]
  apply Additive.ofMul.injective
  rw [hd']
  refine Eq.trans ?_ (he j x).symm
  exact Finset.sum_congr rfl fun i _ => congrArg Additive.ofMul (Category.assoc x.toMul (π i) (f i j)).symm

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points] [DistribMulAction G P.points]

include h in
set_option maxHeartbeats 2000000 in
theorem mixedOrbit
    (hp : ∀ (σ : G) (x : P.points) (j : J), geomPointHom P (A j) (π j) (σ • x) =
      σ • geomPointHom P (A j) (π j) x)
    (orbit : ∀ i j (f : (A i).variety ⟶ (A j).variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints (A i) (A j) f))).Finite ∧
      ∀ σ : G, ∃ (g : (A i).variety ⟶ (A j).variety) (_ : IsMonHom g),
        mapPoints (A i) (A j) g = conjugateAdd σ (mapPoints (A i) (A j) f))
    (f : P.variety ⟶ P.variety) [IsMonHom f] :
    (Set.range (fun σ : G => conjugateAdd σ (mapPoints P P f))).Finite ∧
      ∀ σ : G, ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g),
        mapPoints P P g = conjugateAdd σ (mapPoints P P f) := by
  obtain ⟨u,hu,eu,hs⟩ := mixedFixedAxes A P π h G hp
  let b := fun i j => mapPoints (A i) (A j) (u i ≫ f ≫ π j)
  let F := fun σ : G => conjugateAdd σ (mapPoints P P f)
  have formula (σ : G) (j : J) (x : P.points) :
      geomPointHom P (A j) (π j) (F σ x) =
        ∑ i, conjugateAdd σ (b i j) (geomPointHom P (A i) (π i) x) := by
    change geomPointHom P (A j) (π j) (σ • mapPoints P P f (σ⁻¹ • x)) = _
    rw [hp,← hs (σ⁻¹ • x),map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp]
    let t := σ⁻¹ • geomPointHom P (A i) (π i) x
    change σ • geomPointHom P (A j) (π j) (mapPoints P P f (geomPointHom (A i) P (u i) t)) =
      σ • b i j t
    apply congrArg (fun v : (A j).points => σ • v)
    apply Additive.toMul.injective
    change ((t.toMul ≫ u i) ≫ f) ≫ π j = t.toMul ≫ u i ≫ f ≫ π j
    simp only [Category.assoc]
  constructor
  · let O := fun i j => Set.range (fun σ : G => conjugateAdd σ (b i j))
    letI : ∀ i j, Finite (O i j) := fun i j => (orbit i j (u i ≫ f ≫ π j)).1
    let code : Set.range F → ∀ i j, O i j := fun v i j =>
      ⟨conjugateAdd v.property.choose (b i j),v.property.choose,rfl⟩
    have hc : Function.Injective code := by
      intro v w hcode
      apply Subtype.ext
      rw [← v.property.choose_spec,← w.property.choose_spec]
      apply AddMonoidHom.ext
      intro x
      apply (mixedPointEquiv A P π h).injective
      funext j
      exact (formula _ j x).trans ((Finset.sum_congr rfl fun i _ =>
        DFunLike.congr_fun (congrArg Subtype.val (congrFun (congrFun hcode i) j)) _).trans
          (formula _ j x).symm)
    exact Finite.of_injective code hc
  · intro σ
    choose d hd hd' using fun i j => (orbit i j (u i ≫ f ≫ π j)).2 σ
    apply mixedAssemble A P π h (F σ) d
    intro j x
    rw [formula]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hd' i j).symm _

end
end Q484.Curve
