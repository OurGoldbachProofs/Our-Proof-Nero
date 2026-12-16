import Q484.Geometry.AmbientOperations
import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
open scoped Classical CategoryTheory.MonObj
noncomputable section

attribute [local instance] AbelianVariety.ambientTopology

variable (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]

def padicSection (U : A.variety.left.Opens) (s : Γ(A.variety.left, U))
    (x : A.pointsOver ℚ_[p]) : ℚ_[p] :=
  if hx : x.toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∈ U then sectionValue U s x.toMul.left hx else 0

theorem padicSection_mem (U : A.variety.left.Opens) (hU : pointSupport A.variety A.origin ∈ U) :
    ∀ᶠ x : A.pointsOver ℚ_[p] in 𝓝 0, x.toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∈ U := by
  have ho : IsOpen {x : A.pointsOver ℚ_[p] | x.toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∈ U} :=
    fieldPoint_domain_open (A := A.variety) (L := ℚ_[p]) U
  apply ho.mem_nhds
  rw [← map_zero (A.extend ℚ_[p])]
  change A.origin.left (fieldSpecMap ℚ ℚ_[p] (⊥ : PrimeSpectrum ℚ_[p])) ∈ U
  rw [show fieldSpecMap ℚ ℚ_[p] (⊥ : PrimeSpectrum ℚ_[p]) = (⊥ : PrimeSpectrum ℚ)
    from Subsingleton.elim _ _]
  exact hU

def padicSectionHom (U : A.variety.left.Opens) (hU : pointSupport A.variety A.origin ∈ U) :
    Γ(A.variety.left, U) →+* Germ (𝓝 (0 : A.pointsOver ℚ_[p])) ℚ_[p] where
  toFun s := ↑(padicSection A p U s)
  map_zero' := by
    apply Germ.coe_eq.mpr
    filter_upwards [padicSection_mem A p U hU] with x hx
    change padicSection A p U 0 x = 0
    simp only [padicSection, dite_eq_left hx, sectionValue, map_zero]
  map_one' := by
    apply Germ.coe_eq.mpr
    filter_upwards [padicSection_mem A p U hU] with x hx
    change padicSection A p U 1 x = 1
    simp only [padicSection, dite_eq_left hx, sectionValue, map_one]
  map_add' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [padicSection_mem A p U hU] with x hx
    change padicSection A p U (s + t) x = padicSection A p U s x + padicSection A p U t x
    simp only [padicSection, dite_eq_left hx, sectionValue, map_add]
  map_mul' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [padicSection_mem A p U hU] with x hx
    change padicSection A p U (s * t) x = padicSection A p U s x * padicSection A p U t x
    simp only [padicSection, dite_eq_left hx, sectionValue, map_mul]

theorem padicSection_res {U V : A.variety.left.Opens} (i : V ⟶ U)
    (hV : pointSupport A.variety A.origin ∈ V) (s : Γ(A.variety.left, U)) :
    padicSectionHom A p V hV (A.variety.left.presheaf.map i.op s) =
      padicSectionHom A p U (leOfHom i hV) s := by
  change (↑(padicSection A p V (A.variety.left.presheaf.map i.op s)) :
    Germ (𝓝 (0 : A.pointsOver ℚ_[p])) ℚ_[p]) = ↑(padicSection A p U s)
  rw [Germ.coe_eq]
  filter_upwards [padicSection_mem A p V hV] with x hx
  rw [padicSection, padicSection, dite_eq_left hx, dite_eq_left (leOfHom i hx)]
  have he : ⊤ ≤ x.toMul.left ⁻¹ᵁ V := by
    intro y _
    change x.toMul.left y ∈ V
    have hy : y = (⊥ : PrimeSpectrum ℚ_[p]) := Subsingleton.elim (α := PrimeSpectrum ℚ_[p]) _ _
    rw [hy]
    exact hx
  exact congrArg (fun g : Γ(A.variety.left, U) ⟶ Γ(Spec (.of ℚ_[p]), ⊤) =>
    (Scheme.ΓSpecIso (.of ℚ_[p])).hom (g s)) (x.toMul.left.map_appLE he i.op)

def padicGermCocone : Cocone
    ((TopologicalSpace.OpenNhds.inclusion (pointSupport A.variety A.origin)).op ⋙
      A.variety.left.presheaf) where
  pt := CommRingCat.of (Germ (𝓝 (0 : A.pointsOver ℚ_[p])) ℚ_[p])
  «ι» :=
    { app := fun U => CommRingCat.ofHom (padicSectionHom A p U.unop.1 U.unop.2)
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro s
        exact padicSection_res A p ((TopologicalSpace.OpenNhds.inclusion _).map i.unop)
          V.unop.2 s }

def padicGerm : Lie.localRing A.variety A.origin →+* Germ (𝓝 (0 : A.pointsOver ℚ_[p])) ℚ_[p] :=
  (colimit.desc _ (padicGermCocone A p)).hom

theorem padicGerm_section (U : A.variety.left.Opens) (hU : pointSupport A.variety A.origin ∈ U)
    (s : Γ(A.variety.left, U)) :
    padicGerm A p (A.variety.left.presheaf.germ U (pointSupport A.variety A.origin) hU s) =
      ↑(padicSection A p U s) := by
  exact congrArg (fun g : Γ(A.variety.left, U) ⟶ (padicGermCocone A p).pt => g s)
    (colimit.ι_desc (padicGermCocone A p) (Opposite.op ⟨U, hU⟩))

end
end Q484.Rank
