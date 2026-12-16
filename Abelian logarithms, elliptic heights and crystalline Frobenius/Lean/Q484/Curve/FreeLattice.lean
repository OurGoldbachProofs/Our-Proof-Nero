import Mathlib

namespace Q484.Curve
open scoped DirectSum

theorem lattice_of_split {G H T : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup T] [Finite T] (e : G ≃+ H × T) :
    ∃ g : H →+ G, Function.Injective g ∧ g.range.index ≠ 0 := by
  let g : H →+ G :=
    { toFun := fun h => e.symm (h, 0)
      map_zero' := map_zero e.symm
      map_add' := by intro a b; rw [← map_add]; simp }
  refine ⟨g, fun a b h => congrArg Prod.fst (e.symm.injective h), ?_⟩
  let rep : T → G ⧸ g.range := fun t => QuotientAddGroup.mk (e.symm (0,t))
  have surj : Function.Surjective rep := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨⟨a,t⟩,rfl⟩ := e.symm.surjective x
    refine ⟨t, QuotientAddGroup.eq.mpr ?_⟩
    refine ⟨a, ?_⟩
    change e.symm (a,0) = _
    rw [← map_neg, ← map_add]
    simp
  letI : Finite (G ⧸ g.range) := Finite.of_surjective rep surj
  exact (Nat.card_pos (α := G ⧸ g.range)).ne'

/-- Global lattice input for kummerRankDifference. The finite-generation
hypothesis on each group of number-field points is Mordell–Weil. -/
theorem free_lattice (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ (r : ℕ) (g : (Fin r → ℤ) →+ G), Function.Injective g ∧ g.range.index ≠ 0 := by
  classical
  have h := Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ G)
  obtain ⟨r, ι, hi, p, hp, n, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite (⨁ i, ZMod (p i ^ n i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let a : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
    { Finsupp.equivFunOnFinite with map_add' := by intro x y; rfl }
  exact ⟨r, lattice_of_split (e.trans (a.prodCongr (AddEquiv.refl _)))⟩

/-- A compact local point group with a parametrized open chart. -/
theorem open_lattice {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    (U : AddSubgroup G) (hu : IsOpen (U : Set G)) (e : H ≃+ U) :
    ∃ g : H →+ G, Function.Injective g ∧ g.range.index ≠ 0 := by
  let g := U.subtype.comp e.toAddMonoidHom
  have hg : g.range = U := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).property
    · intro hx
      obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  refine ⟨g, Subtype.val_injective.comp e.injective, ?_⟩
  rw [hg]
  letI := U.quotient_finite_of_isOpen hu
  exact (Nat.card_pos (α := G ⧸ U)).ne'

end Q484.Curve
