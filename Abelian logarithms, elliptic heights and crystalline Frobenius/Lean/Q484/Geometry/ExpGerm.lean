import Q484.Geometry.AmbientCoord
import Q484.Geometry.AdaptedParameters
import Q484.Geometry.SectionExtension

namespace Q484.Geometry.VectorExtension
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
open scoped Classical CategoryTheory.MonObj
noncomputable section

attribute [local instance] ambientTopology
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  (L : Type) [NontriviallyNormedField L] [Algebra K L]

def ambientSection (U : E.total.left.Opens) (s : Γ(E.total.left, U))
    (x : E.ambientPoints L) : L :=
  if hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ U then sectionValue U s x.toMul.left hx else 0

theorem ambientSection_mem (U : E.total.left.Opens) (hU : pointSupport E.total E.origin ∈ U) :
    ∀ᶠ x : E.ambientPoints L in 𝓝 0, x.toMul.left (⊥ : PrimeSpectrum L) ∈ U := by
  have ho : IsOpen {x : E.ambientPoints L | x.toMul.left (⊥ : PrimeSpectrum L) ∈ U} :=
    fieldPoint_domain_open (A := E.total) (L := L) U
  apply ho.mem_nhds
  rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
  change E.origin.left (fieldSpecMap K L (⊥ : PrimeSpectrum L)) ∈ U
  rw [show fieldSpecMap K L (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum K)
    from Subsingleton.elim _ _]
  exact hU

def ambientSectionHom (U : E.total.left.Opens) (hU : pointSupport E.total E.origin ∈ U) :
    Γ(E.total.left, U) →+* Germ (𝓝 (0 : E.ambientPoints L)) L where
  toFun s := ↑(ambientSection E L U s)
  map_zero' := by
    apply Germ.coe_eq.mpr
    filter_upwards [ambientSection_mem E L U hU] with x hx
    change ambientSection E L U 0 x = 0
    simp only [ambientSection, dite_eq_left hx, sectionValue, map_zero]
  map_one' := by
    apply Germ.coe_eq.mpr
    filter_upwards [ambientSection_mem E L U hU] with x hx
    change ambientSection E L U 1 x = 1
    simp only [ambientSection, dite_eq_left hx, sectionValue, map_one]
  map_add' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [ambientSection_mem E L U hU] with x hx
    change ambientSection E L U (s + t) x = ambientSection E L U s x + ambientSection E L U t x
    simp only [ambientSection, dite_eq_left hx, sectionValue, map_add]
  map_mul' s t := by
    apply Germ.coe_eq.mpr
    filter_upwards [ambientSection_mem E L U hU] with x hx
    change ambientSection E L U (s * t) x = ambientSection E L U s x * ambientSection E L U t x
    simp only [ambientSection, dite_eq_left hx, sectionValue, map_mul]

theorem ambientSection_res {U V : E.total.left.Opens} (i : V ⟶ U)
    (hV : pointSupport E.total E.origin ∈ V) (s : Γ(E.total.left, U)) :
    ambientSectionHom E L V hV (E.total.left.presheaf.map i.op s) =
      ambientSectionHom E L U (leOfHom i hV) s := by
  change (↑(ambientSection E L V (E.total.left.presheaf.map i.op s)) :
    Germ (𝓝 (0 : E.ambientPoints L)) L) = ↑(ambientSection E L U s)
  rw [Germ.coe_eq]
  filter_upwards [ambientSection_mem E L V hV] with x hx
  rw [ambientSection, ambientSection, dite_eq_left hx, dite_eq_left (leOfHom i hx)]
  have he : ⊤ ≤ x.toMul.left ⁻¹ᵁ V := by
    intro y _
    change x.toMul.left y ∈ V
    have hy : y = (⊥ : PrimeSpectrum L) := Subsingleton.elim (α := PrimeSpectrum L) _ _
    rw [hy]
    exact hx
  exact congrArg (fun g : Γ(E.total.left, U) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g s)) (x.toMul.left.map_appLE he i.op)

def ambientGermCocone : Cocone
    ((TopologicalSpace.OpenNhds.inclusion (pointSupport E.total E.origin)).op ⋙
      E.total.left.presheaf) where
  pt := CommRingCat.of (Germ (𝓝 (0 : E.ambientPoints L)) L)
  «ι» :=
    { app := fun U => CommRingCat.ofHom (ambientSectionHom E L U.unop.1 U.unop.2)
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro s
        exact ambientSection_res E L ((TopologicalSpace.OpenNhds.inclusion _).map i.unop)
          V.unop.2 s }

def ambientGerm : Lie.localRing E.total E.origin →+* Germ (𝓝 (0 : E.ambientPoints L)) L :=
  (colimit.desc _ (ambientGermCocone E L)).hom

theorem ambientGerm_section (U : E.total.left.Opens) (hU : pointSupport E.total E.origin ∈ U)
    (s : Γ(E.total.left, U)) :
    ambientGerm E L (E.total.left.presheaf.germ U (pointSupport E.total E.origin) hU s) =
      ↑(ambientSection E L U s) := by
  exact congrArg (fun g : Γ(E.total.left, U) ⟶ (ambientGermCocone E L).pt => g s)
    (colimit.ι_desc (ambientGermCocone E L) (Opposite.op ⟨U, hU⟩))
variable {L} {ρ : Type} [Fintype ρ]
    (exp : (ρ → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)

include he h0 in
theorem exp_zero_tendsto : Tendsto exp (𝓝 0) (𝓝 0) := by
  simpa only [ContinuousAt, h0] using he

def expPullGerm :
    Germ (𝓝 (0 : E.ambientPoints L)) L →+* Germ (𝓝 (0 : ρ → L)) L where
  toFun g := g.compTendsto exp (exp_zero_tendsto E exp he h0)
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def expGerm :
    Lie.localRing E.total E.origin →+* Germ (𝓝 (0 : ρ → L)) L :=
  (expPullGerm E exp he h0).comp (ambientGerm E L)

theorem expGerm_apply (a : Lie.localRing E.total E.origin) :
    expGerm E exp he h0 a =
      (ambientGerm E L a).compTendsto exp (exp_zero_tendsto E exp he h0) := rfl

theorem expGerm_section {b : ℕ} (D : E.parameters (Fin b)) (i : Fin b) :
    expGerm E exp he h0 (D.germ i) =
      ↑(fun v => E.ambientCoord D (exp v) i) := by
  rw [expGerm_apply, RegularChart.germ, ambientGerm_section, Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  filter_upwards [(exp_zero_tendsto E exp he h0).eventually
    (ambientSection_mem E L D.U D.he)] with v hv
  unfold Function.comp ambientSection ambientCoord
  rw [dite_eq_left hv, dite_eq_left hv]
  rfl
private theorem origin_augmentation_section {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A} (U : A.left.Opens) (hu : pointSupport A e ∈ U)
    (s : Γ(A.left, U)) :
    Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) hu s) =
      sectionValue U s e.left hu := by
  have he' : ⊤ ≤ e.left ⁻¹ᵁ U := by
    intro y _
    change e.left y ∈ U
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hu
  have heq : A.left.presheaf.germ U (pointSupport A e) hu ≫
      (A.left.presheaf.stalkCongr (.of_eq
        (show pointSupport A e = e.left (IsLocalRing.closedPoint K) from
          congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)))).hom ≫
      Scheme.stalkClosedPointTo e.left =
      e.left.appLE U ⊤ he' ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    erw [TopCat.Presheaf.stalkCongr_hom, ← Category.assoc,
      TopCat.Presheaf.germ_stalkSpecializes, Scheme.germ_stalkClosedPointTo,
      Scheme.Hom.appLE, Category.assoc]
    rfl
  exact congrArg (fun u : Γ(A.left, U) ⟶ CommRingCat.of K => u s) heq
variable (L) in
theorem ambientSection_zero 
    (U : E.total.left.Opens) (hU : pointSupport E.total E.origin ∈ U)
    (s : Γ(E.total.left, U)) :
    ambientSection E L U s 0 = algebraMap K L (sectionValue U s E.origin.left hU) := by
  have hx := (ambientSection_mem E L U hU).self_of_nhds
  rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))] at hx ⊢
  rw [ambientSection, dite_eq_left hx]
  exact sectionValue_fieldSpecMap U s E.origin.left hx hU

theorem expGerm_zero 
    (a : Lie.localRing E.total E.origin) (f : (ρ → L) → L)
    (hf : (↑f : Germ (𝓝 (0 : ρ → L)) L) = expGerm E exp he h0 a) :
    f 0 = algebraMap K L (Lie.augmentation E.total E.origin a) := by
  obtain ⟨U, hU, s, hs⟩ := E.total.left.presheaf.exists_germ_eq a
  rw [← hs, expGerm_apply, ambientGerm_section, Germ.coe_compTendsto] at hf
  have hz := (Germ.coe_eq.mp hf).self_of_nhds
  rw [← hs, origin_augmentation_section]
  change f 0 = ambientSection E L U s (exp 0) at hz
  rw [hz, h0, ambientSection_zero E L U hU]

theorem expGerm_constants (k : K) :
    E.expGerm exp he h0 (Lie.constants E.total E.origin k) =
      (↑(fun _ : ρ → L => algebraMap K L k) : Germ (𝓝 (0 : ρ → L)) L) := by
  change E.expGerm exp he h0 (E.total.left.presheaf.germ ⊤
    (pointSupport E.total E.origin) trivial (baseConstant E.total k)) = _
  erw [expGerm_apply, E.ambientGerm_section L ⊤ trivial (baseConstant E.total k), Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro v
  let x := (exp v).toMul.left
  have hw : x ≫ E.total.hom = fieldSpecMap K L := Over.w (exp v).toMul
  change ambientSection E L ⊤ (baseConstant E.total k) (exp v) = algebraMap K L k
  erw [ambientSection, dite_eq_left (show x (⊥ : PrimeSpectrum L) ∈ (⊤ : E.total.left.Opens) from trivial)]
  unfold sectionValue baseConstant
  have happ : x.appLE ⊤ ⊤ (show ⊤ ≤ x ⁻¹ᵁ ⊤ from le_rfl) = x.appTop :=
    Scheme.Hom.appLE_eq_app x (U := ⊤)
  erw [happ]
  change (Scheme.ΓSpecIso (.of L)).hom ((x ≫ E.total.hom).appTop
    ((Scheme.ΓSpecIso (.of K)).inv k)) = _
  rw [hw]
  have hc := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L)))
    ((Scheme.ΓSpecIso (.of K)).inv k)
  exact hc.trans (congrArg (algebraMap K L)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id k))

theorem expGerm_represent
    (han : ∀ b : ℕ, ∀ B : E.parameters (Fin b), AnalyticAt L (E.ambientCoord B ∘ exp) 0)
    (a : Lie.localRing E.total E.origin) :
    ∃ f : (ρ → L) → L, (↑f : Germ (𝓝 (0 : ρ → L)) L) = E.expGerm exp he h0 a ∧
      DifferentiableAt L f 0 := by
  obtain ⟨B,hB⟩ := chart_of_germs E.total E.origin (fun _ : Fin 1 => a)
  refine ⟨fun v => E.ambientCoord B (exp v) 0, ?_,
    differentiableAt_pi.mp (han 1 B).differentiableAt 0⟩
  exact (E.expGerm_section exp he h0 B 0).symm.trans
    (congrArg (E.expGerm exp he h0) (hB 0))

end
end Q484.Geometry.VectorExtension

