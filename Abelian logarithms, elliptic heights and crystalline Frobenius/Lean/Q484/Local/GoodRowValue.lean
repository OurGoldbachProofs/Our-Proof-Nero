import Q484.Local.GoodRowDen
import Q484.Local.LetterClearingValue
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField IsDedekindDomain

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))

theorem goodRowValue
    (hn : ¬p ∣ N) (e : ℕ) (x : FullGrid (Fin n) N) (I : Ideal (𝓞 F))
    (hI : maximalRow C Q label x I)
    (hrow : ∀ (hx : chartKeep C Q label x) j u,
      ‖algebraMap F (receiveField F p place v)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e)
    {bits D a b₀ J : ℕ} (hb : 0 < b₀) {z : F}
    (hz : IdealClears (letterIdeal I bits D a b₀ J) z) :
    ‖algebraMap F (receiveField F p place v) z‖ ≤
      ((p : ℝ)^e)^D * ((((p : ℝ)^e)^a * b₀)^J * J.factorial) * 2^bits := by
  obtain ⟨r,hr,hne,he⟩ := goodRowDen C Q label p place v hn e x I hI hrow
  have hc := letterClearingValue (algebraMap F (receiveField F p place v)) hr hne hb hz
  have h₂ : ‖(2 : receiveField F p place v)‖⁻¹ ≤ (2 : ℝ) := by
    simpa using padic_integer_inverse_le p (L := receiveField F p place v)
      (show 0 < (2 : ℕ) by decide)
  have h₀ := padic_integer_inverse_le p (L := receiveField F p place v) hb
  have hJ := padic_integer_inverse_le p (L := receiveField F p place v) (Nat.factorial_pos J)
  rw [he] at hc
  have hR : 0 ≤ (p : ℝ)^e := by positivity
  generalize (p : ℝ)^e = R at hc hR ⊢
  simp only [mul_inv, ← inv_pow, inv_inv] at hc
  refine hc.trans ?_
  gcongr

end Q484.Local
