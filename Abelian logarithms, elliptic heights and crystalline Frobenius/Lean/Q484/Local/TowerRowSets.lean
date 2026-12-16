import Q484.Local.TowerLetterBounds
import Q484.Local.GoodRowValue
open Q484.Smooth Q484.AddChange
open NumberField IsDedekindDomain Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K Ω L : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}

    {V : Type} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

/-- On a single level we retain the division relation over the division
field, the formula in every complex conjugate chart, and the bounded
algebraic coordinates at every receiving embedding. -/
theorem towerRowSets [NumberField K] [IsAlgClosed L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (P : E.points)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      exp (((m r ^ k : ℕ) : ℂ)⁻¹ • u))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (rows : receivingRows E e v C.U C.coord B k m D Q label) :
    ∃ c e₀ : ℕ, B ≤ (p : ℝ)^e₀ ∧ ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] [NumberField (D r)] [FiniteDimensional K (D r)],
      m r ^ k • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P ∧
      ∃ (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
        (hf : ∀ g : D r ≃ₐ[K] D r, g • (m r ^ k • Q r) = m r ^ k • Q r),
      (∀ (g : D r ≃ₐ[K] D r) (x : FullGrid (Fin n) (m r ^ k)) (j : Option (Fin n)) (z : Fin n → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D r) Ω g))
          (gridBlock (Q r) (label r) x j) + exp (t.symm z) =
        exp (t.symm (gridLog period t u (fullGridPerm (label r) hi ho (Q r) hf g x) j + z))) ∧
    ∀ w : ↥(primesOverFinset place (𝓞 (D r))), ∃ s : Finset (FullGrid (Fin n) (m r ^ k)),
      s.card * (m r ^ k)^2 ≤ (n+1)*(2*c) * Nat.card (FullGrid (Fin n) (m r ^ k)) ∧
      ∀ x ∉ s, ∃ hx : chartKeep C (Q r) (label r) x, ∀ j a,
        ‖algebraMap (D r) (receiveField (D r) p place w)
          (sectionValue C.U (C.coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e₀ := by
  obtain ⟨c,e₀,he,h⟩ := towerLetterBounds E e v C B p hn place heq P period exp ker t u point labels data rows
  refine ⟨c,e₀,he,?_⟩
  filter_upwards [h] with r hr
  intro _ _ _
  obtain ⟨hQ,hi,ho,hf,hg,σ,hσ,habs,hs⟩ := hr
  refine ⟨hQ,hi,ho,hf,hg,?_⟩
  intro w
  obtain ⟨b,bad,hbad,hperm,hsplit,hrows⟩ := hs w
  refine ⟨bad,hbad,?_⟩
  intro x hx
  obtain ⟨hk,hrow,_⟩ := hrows x hx
  exact ⟨hk,fun j a => (hrow j a).trans he⟩

end Q484.Local
