import Q484.Local.GoodRowValue
import Q484.Local.TestedLetterTrace

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField IsDedekindDomain

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem goodRowFamily {Y : Type}
    (hn : ¬p ∣ N) (B : ℝ)
    (I : FullGrid (Fin n) N → Ideal (𝓞 F))
    (hI : ∀ x, maximalRow C Q label x (I x))
    (source : Y → FullGrid (Fin n) N) (U : Matrix Y Y F)
    {bits D a b₀ J : ℕ} (hb : 0 < b₀)
    (hz : ∀ y x, IdealClears (letterIdeal (I (source y)) bits D a b₀ J) (U y x)) :
    ∃ e : ℕ, B ≤ (p : ℝ)^e ∧
    ∀ (v : ↥(primesOverFinset place (𝓞 F))) y,
      (∀ (hx : chartKeep C Q label (source y)) j u,
        ‖algebraMap F (receiveField F p place v)
          (sectionValue C.U (C.coord u) (gridBlock Q label (source y) j).toMul.left (hx j))‖ ≤ B) →
      ∀ x, ‖algebraMap F (receiveField F p place v) (U y x)‖ ≤
        ((p : ℝ)^e)^D * ((((p : ℝ)^e)^a * b₀)^J * J.factorial) * 2^bits := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  refine ⟨e,he.le,?_⟩
  intro v y hrow x
  exact goodRowValue C Q label p place v hn e (source y) (I (source y)) (hI (source y))
    (fun hx j u => (hrow hx j u).trans he.le) hb (hz y x)

end Q484.Local
