import Q484.AddGraph.Model

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K R T : Type} [Field K] [CommRing R] [Algebra K R]

private theorem chartEqualizerIdeal (A : AbelianVariety K)
    (u v : Over.mk (chartBase K R) ⟶ A.variety) :
    ∃ I : Ideal R, ∀ (F : Type) [Field F] [Algebra K F] (ev : R →ₐ[K] F),
      I ≤ RingHom.ker ev.toRingHom ↔ chartPull ev ≫ u = chartPull ev ≫ v := by
  obtain ⟨G, m, hm, he, hl⟩ := AddGraph.closed_equalizer u v
  let U : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine ⟨Ideal.comap (Scheme.ΓSpecIso (.of R)).inv.hom (m.left.ker.ideal U), ?_⟩
  intro F _ _ ev
  let p := Spec.map (CommRingCat.ofHom ev.toRingHom)
  have hp (x : R) : (Scheme.ΓSpecIso (.of R)).inv x ∈ p.ker.ideal U ↔
      x ∈ RingHom.ker ev.toRingHom := by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, RingHom.mem_ker]
    change p.appTop ((Scheme.ΓSpecIso (.of R)).inv x) = 0 ↔ ev x = 0
    have h : p.appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
        (Scheme.ΓSpecIso (.of F)).inv (ev x) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev.toRingHom)).symm x
    rw [h, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of F)).inv).1]
  constructor
  · intro h
    have hk : m.left.ker ≤ p.ker := by
      apply Scheme.IdealSheafData.le_of_isAffine (X := Spec (.of R))
      intro s hs
      obtain ⟨x, rfl⟩ :=
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2 s
      exact (hp x).mpr (@h x hs)
    let g := IsClosedImmersion.lift m.left p hk
    have hg : g ≫ m.left = p := IsClosedImmersion.lift_fac _ _ _
    have hw : g ≫ G.hom = chartBase K F := by
      rw [← Over.w m, ← Category.assoc, hg]
      exact Over.w (chartPull ev)
    let a : Over.mk (chartBase K F) ⟶ G := Over.homMk g hw
    have ha : a ≫ m = chartPull ev := Over.OverMorphism.ext hg
    rw [← ha, Category.assoc, Category.assoc, he]
  · intro h
    obtain ⟨g, hg⟩ := hl _ (chartPull ev) h
    have hg' : g.left ≫ m.left = p := congrArg (fun z => z.left) hg
    have hk := g.left.le_ker_comp m.left
    rw [hg'] at hk
    intro x hx
    exact (hp x).mp (hk U hx)

theorem shiftGraph [Nonempty T] (A : AbelianVariety K)
    (Y t : T → (Over.mk (chartBase K R) ⟶ A.variety)) :
    ∃ I : Ideal R, ∀ (F : Type) [Field F] [Algebra K F] (ev : R →ₐ[K] F),
      I ≤ RingHom.ker ev.toRingHom ↔ ∃ x : A.pointsOver F, ∀ r,
        Additive.ofMul (chartPull ev ≫ Y r) = Additive.ofMul (chartPull ev ≫ t r) + x := by
  obtain ⟨i⟩ := ‹Nonempty T›
  choose I hI using fun r => chartEqualizerIdeal A (Y r / t r) (Y i / t i)
  refine ⟨⨆ r, I r, ?_⟩
  intro F _ _ ev
  rw [iSup_le_iff]
  simp only [hI, GrpObj.comp_div]
  let y : T → A.pointsOver F := fun r => Additive.ofMul (chartPull ev ≫ Y r)
  let z : T → A.pointsOver F := fun r => Additive.ofMul (chartPull ev ≫ t r)
  change (∀ r, y r - z r = y i - z i) ↔ ∃ x : A.pointsOver F, ∀ r, y r = z r + x
  constructor
  · intro h
    exact ⟨y i - z i, fun r => (sub_eq_iff_eq_add.mp (h r)).trans (add_comm _ _)⟩
  · rintro ⟨x, h⟩ r
    rw [h r, h i, add_sub_cancel_left, add_sub_cancel_left]

end Q484.Projection
