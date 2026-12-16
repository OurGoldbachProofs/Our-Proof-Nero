import Q484.PositiveSection.LetterGoodArchUniform
import Q484.Readout.RowHeightEquiv

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division

theorem letterGoodArchPlaces {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N k q : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hk : 0 < k) (R : ℝ) (w : ℕ) (hq : q * (k * (n+1)) ≤ ⌊R⌋₊ ^ 40)
    (h : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
      ∀ ψ : L →ₐ[K] ℂ, ∃ bad : Fin N → Finset (Fin n → ZMod N),
      (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
      ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ j, x.2.2 j ∉ bad 0) →
        rowHeight C Q label x ψ.toRingHom ≤ R ^ w) :
    ∃ arch : InfinitePlace L → (Fin k → FullGrid (Fin n) N) → Prop,
      (∀ l x, (Finset.univ.filter fun a : Fin k × Option (Fin n) → Fin n → ZMod N =>
        ¬ arch l (x + orderedTorsionEmbed (Fin n) N k a)).card * q ≤
          Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N)) ∧
      ∀ l x, arch l x → ∀ i, rowHeight C Q label (x i) l.embedding ≤ R ^ w := by
  apply letterGoodArchFraction hk R w hq
    (fun (l : InfinitePlace L) x => rowHeight C Q label x l.embedding)
  intro l
  let σ := l.embedding.comp (algebraMap K L)
  letI := σ.toAlgebra
  let ψ : L →ₐ[K] ℂ := { l.embedding with commutes' := fun _ => rfl }
  exact h σ ψ

end Q484.PositiveSection

