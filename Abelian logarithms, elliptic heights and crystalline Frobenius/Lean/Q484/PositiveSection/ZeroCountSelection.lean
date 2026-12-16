import Q484.PositiveSection.ZeroCount

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem zeroCountSelection {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) :
    ∃ (q : ℕ) (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace F → FullGrid (Fin n) N → Prop),
      0 < q ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C Q label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock Q label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧
      ∀ {R : Type} [Fintype R] {q' : ℕ}, q' * Fintype.card R ≤ q →
      (∀ w (x : R → FullGrid (Fin n) N),
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ ∀ r, accept w (x r + gridTorsionEmbed (Fin n) N a)).card * q' ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w (x : R → FullGrid (Fin n) N),
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ ∀ r, arch w (x r + gridTorsionEmbed (Fin n) N a)).card * q' ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) := by
  obtain ⟨q, accept, arch, hq, _, _, _, hprob, hrec, har, hheight, hval, _⟩ := sel
  refine ⟨q, accept, arch, hq, hprob, hheight, hval, ?_⟩
  intro R _ q' hq'
  exact ⟨fun w => zeroCountGrid (accept w) (hrec w) hq',
    fun w => zeroCountGrid (arch w) (har w) hq'⟩

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroCountSelection
