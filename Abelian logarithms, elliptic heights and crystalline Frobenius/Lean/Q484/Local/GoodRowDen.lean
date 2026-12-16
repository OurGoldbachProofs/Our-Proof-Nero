import Q484.Local.MaximalRowUnit
import Q484.Local.ReceiveRatio
import Q484.AddChange.LetterIdeal
import Q484.Local.GroupDenominator
import Q484.Division.ReceivePadic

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

theorem goodRowDen
    (hn : ¬p ∣ N) (e : ℕ) (x : FullGrid (Fin n) N) (I : Ideal (𝓞 F))
    (hI : maximalRow C Q label x I)
    (hrow : ∀ (hx : chartKeep C Q label x) j u,
      ‖algebraMap F (receiveField F p place v)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e) :
    ∃ r ∈ I, r ≠ 0 ∧
      ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F r)‖ = ((p : ℝ)^e)⁻¹ := by
  let s := (p : 𝓞 F)^e
  have hs : ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F s)‖ = ((p : ℝ)^e)⁻¹ := by
    simp only [s, map_pow, map_natCast, norm_pow, receive_norm_cast, inv_pow]
  have hpos : 0 < (p : ℝ)^e := pow_pos (by exact_mod_cast hp.out.pos) _
  have hc (z : F) (hz : ‖algebraMap F (receiveField F p place v) z‖ ≤ (p : ℝ)^e) :
      (vPrime (NeZero.ne place) v).valuation F (algebraMap (𝓞 F) F s * z) ≤ 1 := by
    apply receive_compatible F p place v
    rw [map_mul, norm_mul, hs]
    exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hz)
  have hone : 1 ≤ (p : ℝ)^e := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  obtain ⟨a,ha,haI⟩ := maximalRowUnit C Q label x I (vPrime (NeZero.ne place) v) s hI
    (fun _ => hc _ ((receiveRatio F p place v x.1.val N hn).trans hone))
    (fun hx j u => hc _ (hrow hx j u))
  have he : ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F (a*s))‖ =
      ((p : ℝ)^e)⁻¹ := by
    rw [map_mul, map_mul, norm_mul, receive_unit F p place v a ha, one_mul, hs]
  refine ⟨a*s,haI,?_,he⟩
  intro h
  rw [h, map_zero, map_zero, norm_zero] at he
  exact (inv_pos.mpr hpos).ne he

end Q484.Local
