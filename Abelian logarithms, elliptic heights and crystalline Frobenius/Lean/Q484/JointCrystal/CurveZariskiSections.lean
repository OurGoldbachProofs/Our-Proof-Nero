import Q484.JointCrystal.CurveRefineOpen
open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Local Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem curve_zariski_sections
    {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {A G : Over (Spec (.of K))}
    (base : Over.mk (chartBase K B) ⟶ A) (p : G ⟶ A)
    (loc : ∀ x : PrimeSpectrum B, ∃ U : (Spec (.of B)).Opens, x ∈ U ∧
      ∃ s : openSource (Over.mk (chartBase K B)) U ⟶ G,
        s ≫ p = openArrow (Over.mk (chartBase K B)) U ≫ base) :
    ∃ (J : Type) (_ : Fintype J) (f g : J → B),
      (∑ j, g j * f j) = 1 ∧ ∀ j,
        ∃ s : Over.mk (chartBase K (Localization.Away (f j))) ⟶ G,
          s ≫ p = curveChartRefine K (f j) ≫ base := by
  classical
  have point (x : PrimeSpectrum B) : ∃ f : B, x ∈ PrimeSpectrum.basicOpen f ∧
      ∃ s : Over.mk (chartBase K (Localization.Away f)) ⟶ G,
        s ≫ p = curveChartRefine K f ≫ base := by
    obtain ⟨U,hx,s,hs⟩ := loc x
    obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,ha,hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
    exact ⟨a,ha,curveChartRefine_section a U hle base p s hs⟩
  choose a ha sec using point
  obtain ⟨t,ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set (PrimeSpectrum B))).elim_finite_subcover
    (fun x => (PrimeSpectrum.basicOpen (a x) : Set (PrimeSpectrum B)))
    (fun x => (PrimeSpectrum.basicOpen (a x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,ha x⟩)
  let f : ↥t → B := fun j => a j.val
  have htop : Ideal.span (Set.range f) = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn
    let x : PrimeSpectrum B := ⟨m,hm.isPrime⟩
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    change a j ∉ m at hx
    exact hx
      (hle (Ideal.subset_span (show a j ∈ Set.range f from ⟨⟨j,hj⟩,rfl⟩)))
  have h1 : (1 : B) ∈ Ideal.span (Set.range f) := by rw [htop]; trivial
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  refine ⟨↥t,inferInstance,f,g,?_,fun j => sec j.val⟩
  exact hg

end Q484.JointCrystal
