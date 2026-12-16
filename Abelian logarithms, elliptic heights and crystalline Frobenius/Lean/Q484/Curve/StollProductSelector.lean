import Q484.Curve.QuotientEvaluation
import Q484.Curve.MultiFactorAxes

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F I : Type} [Field F]

theorem stollProductIdempotent (e : I → ℕ) (Afac : I → AbelianVariety F)
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (Afac j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Afac j.1).variety) ProdA.variety proj))
    (S : I → Prop) [DecidablePred S] :
    ∃ (u : ProdA.variety ⟶ ProdA.variety) (_ : IsMonHom u), u ≫ u = u ∧
      ∀ i b, u ≫ proj ⟨i,b⟩ = if S i then proj ⟨i,b⟩ else 1 := by
  let d : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (Afac j.1).variety :=
    fun j => if S j.1 then proj j else 1
  let u : ProdA.variety ⟶ ProdA.variety := Fan.IsLimit.lift hprod d
  have hu (j) : u ≫ proj j = d j := Fan.IsLimit.fac hprod d j
  have mon : IsMonHom u := by
    apply isMonHom_of_additive
    intro T x y
    apply Fan.IsLimit.hom_ext hprod
    intro j
    change ((x.toMul * y.toMul) ≫ u) ≫ proj j =
      ((x.toMul ≫ u) * (y.toMul ≫ u)) ≫ proj j
    rw [MonObj.mul_comp _ _ (proj j), Category.assoc, Category.assoc, Category.assoc, hu]
    by_cases h : S j.1
    · simpa only [d,if_pos h] using MonObj.mul_comp x.toMul y.toMul (proj j)
    · simp [d,h,MonObj.comp_one]
  refine ⟨u,mon,?_,fun i b => hu ⟨i,b⟩⟩
  apply Fan.IsLimit.hom_ext hprod
  intro j
  change (u ≫ u) ≫ proj j = u ≫ proj j
  rw [Category.assoc,hu]
  by_cases h : S j.1
  · simpa only [d,if_pos h] using hu j
  · simp [d,h,MonObj.comp_one]

private theorem stollSelectorComm (A P : AbelianVariety F) (f : A.variety ⟶ P.variety)
    [IsMonHom f] (m : ℤ) : A.multiplication m ≫ f = f ≫ P.multiplication m := by
  let l : schemePoints A.variety A.variety →+ schemePoints P.variety A.variety :=
    { toFun := fun x => Additive.ofMul (x.toMul ≫ f)
      map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := A.variety) f)
      map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f) }
  have le : l (Additive.ofMul (𝟙 A.variety)) = Additive.ofMul f :=
    congrArg Additive.ofMul (Category.id_comp f)
  exact (congrArg Additive.toMul ((map_zsmul l m (Additive.ofMul (𝟙 A.variety))).trans
    (congrArg (fun x => m • x) le))).trans (P.multiplication_apply m (Additive.ofMul f)).symm

theorem stollProductSelector [IsAlgClosed F] (e : I → ℕ) (A₀ : AbelianVariety F)
    (Afac : I → AbelianVariety F)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (Afac i).variety))
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (Afac j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Afac j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (S : I → Prop) [DecidablePred S] :
    ∃ (r : A₀.variety ⟶ A₀.variety) (_ : IsMonHom r) (t : ℤ), 0 < t ∧
      ∀ i b, r ≫ π i b = if S i then A₀.multiplication t ≫ π i b else 1 := by
  obtain ⟨u,mu,_,hu⟩ := stollProductIdempotent e Afac ProdA proj hprod S
  obtain ⟨n,g,_,hn,mg,hg,_,_⟩ := quotient_isogeny_inverse A₀ ProdA φ
  have inv : g ≫ φ = ProdA.multiplication n := by
    apply Over.OverMorphism.ext
    have : EffectiveEpi φ.left := by infer_instance
    apply (cancel_epi φ.left).mp
    have eq : φ ≫ g ≫ φ = φ ≫ ProdA.multiplication n := by
      rw [← Category.assoc,hg,stollSelectorComm A₀ ProdA φ]
    exact congrArg (fun z : A₀.variety ⟶ ProdA.variety => z.left) eq
  refine ⟨φ ≫ u ≫ g,inferInstance,n,by exact_mod_cast hn,?_⟩
  intro i b
  rw [← fac,Category.assoc,Category.assoc,← Category.assoc g φ,inv,
    ← Category.assoc u,← stollSelectorComm ProdA ProdA u,Category.assoc,hu,
    ← Category.assoc φ (ProdA.multiplication _),← stollSelectorComm A₀ ProdA φ,Category.assoc]
  by_cases h : S i <;> simp [h,MonObj.comp_one]

end Q484.Curve
