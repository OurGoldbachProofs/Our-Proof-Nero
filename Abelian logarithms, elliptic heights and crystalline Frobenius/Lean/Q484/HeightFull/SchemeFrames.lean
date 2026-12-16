import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Height
variable {O : Type} [CommRing O] {S : Scheme.{0}} {X Y : Over S}

theorem local_section_surjective [IsLocalRing O] (base : Spec (.of O) ⟶ S) (π : X ⟶ Y)
    (sections : ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι) :
    Function.Surjective (fun x : Over.mk base ⟶ X => x ≫ π) := by
  intro y
  obtain ⟨U,hu,s,hs⟩ := sections (y.left (IsLocalRing.closedPoint O))
  have hr : Set.range y.left ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    have ht : ⊤ ≤ y.left ⁻¹ᵁ U :=
      ((IsLocalRing.closedPoint_mem_iff (R := O) (y.left ⁻¹ᵁ U)).mp hu).ge
    exact ht (show x ∈ (⊤ : (Spec (.of O)).Opens) from trivial)
  let z := IsOpenImmersion.lift U.ι y.left hr ≫ s
  have hz : z ≫ π.left = y.left := by
    unfold z
    rw [Category.assoc,hs,IsOpenImmersion.lift_fac]
  have hw : z ≫ X.hom = base := by
    rw [← Over.w π, ← Category.assoc,hz]
    exact Over.w y
  refine ⟨Over.homMk z hw, ?_⟩
  apply Over.OverMorphism.ext
  exact hz

private def unitLine (u : Oˣ) : O ≃ₗ[O] O where
  toFun x := x * ↑u
  invFun x := x * ↑u⁻¹
  map_add' := fun x y => add_mul x y _
  map_smul' := fun x y => mul_assoc x y _
  left_inv := fun x => by simp [mul_assoc]
  right_inv := fun x => by simp [mul_assoc]

private noncomputable def lineUnits (O : Type) [CommRing O] :
    (O ≃ₗ[O] O) ≃ Additive Oˣ := by
  refine (Equiv.ofBijective (unitLine (O := O)) ?_).symm.trans Additive.ofMul
  constructor
  · intro u v h
    apply Units.ext
    simpa [unitLine] using congrArg (fun e : O ≃ₗ[O] O => e 1) h
  · intro e
    have h (x : O) : x * e 1 = e x := by simpa using (map_smul e x (1 : O)).symm
    have hu : e.symm 1 * e 1 = 1 := (h _).trans (e.apply_symm_apply _)
    refine ⟨⟨e 1,e.symm 1,(mul_comm _ _).trans hu,hu⟩, ?_⟩
    exact LinearEquiv.ext h

variable {D A J : Type} [AddCommGroup D] [AddCommGroup A]

theorem scheme_torus_frames [IsLocalRing O] (base : Spec (.of O) ⟶ S) (π : X ⟶ Y)
    (sections : ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι)
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ A)
    (top : D ≃ (Over.mk base ⟶ X)) (bottom : A ≃ (Over.mk base ⟶ Y))
    (comm : ∀ d, top d ≫ π = bottom (projO d))
    (inj : Function.Injective torusO)
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y) :
    ∀ a, ∃ L : J → ModuleCat.{0} O, (∀ s, Module.Invertible O (L s)) ∧
      Nonempty ((∀ s, O ≃ₗ[O] L s) ≃ {d // projO d = a}) := by
  intro a
  obtain ⟨x,hx⟩ := local_section_surjective base π sections (bottom a)
  obtain ⟨d,rfl⟩ := top.surjective x
  have hd : projO d = a := bottom.injective ((comm d).symm.trans hx)
  let f : (J → Additive Oˣ) → {y // projO y = a} := fun z =>
    ⟨torusO z + d, by rw [map_add,(exactO _).mpr ⟨z,rfl⟩,zero_add,hd]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact inj (add_right_cancel (show torusO u + d = torusO v + d from congrArg Subtype.val h))
    · intro y
      obtain ⟨z,hz⟩ := (exactO (y.val - d)).mp (by rw [map_sub,y.property,hd,sub_self])
      refine ⟨z,Subtype.ext ?_⟩
      change torusO z + d = y.val
      rw [hz,sub_add_cancel]
  refine ⟨fun _ => ModuleCat.of O O, fun _ => ?_, ⟨?_⟩⟩
  · change Module.Invertible O O
    infer_instance
  · exact (Equiv.piCongrRight fun _ : J => lineUnits O).trans (Equiv.ofBijective f hf)

end Q484.Height
