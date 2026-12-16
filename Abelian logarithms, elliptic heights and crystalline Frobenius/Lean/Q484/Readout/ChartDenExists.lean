import Q484.Readout.ChartGridDen

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical nonZeroDivisors
namespace Q484.Readout
open Q484.Geometry Q484.Smooth

theorem finiteIdealClears {L Idx : Type} [Field L] [NumberField L] [Finite Idx] (f : Idx → L) :
    ∃ I : Ideal (𝓞 L), I ≠ ⊥ ∧ ∀ i, IdealClears I (f i) := by
  letI := Fintype.ofFinite Idx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 L)⁰ Finset.univ f
  refine ⟨Ideal.span {b.val}, mt Ideal.span_singleton_eq_bot.mp
    (nonZeroDivisors.ne_zero b.property), ?_⟩
  intro i a ha
  obtain ⟨c,hc⟩ := hb i (Finset.mem_univ _)
  rw [Algebra.smul_def] at hc
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨d * c, ?_⟩
  rw [map_mul, map_mul, hc]
  ac_rfl

theorem chartDenExists {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L) :
    ∃ I₀ : Ideal (𝓞 L), I₀ ≠ ⊥ ∧
      ∀ x (hx : chartKeep C Q label x) j u, IdealClears I₀
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)) := by
  obtain ⟨I,hI,h⟩ := finiteIdealClears
    (fun a : {x // chartKeep C Q label x} × Option (Fin n) × ρ =>
      sectionValue C.U (C.coord a.2.2) (gridBlock Q label a.1.val a.2.1).toMul.left
        (a.1.property a.2.1))
  exact ⟨I,hI,fun x hx j u => h (⟨x,hx⟩, j, u)⟩

end Q484.Readout

