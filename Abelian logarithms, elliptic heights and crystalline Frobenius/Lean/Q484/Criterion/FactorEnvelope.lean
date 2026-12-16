import Q484.Local.CorrectedEnvelope

namespace Q484.Criterion
open NumberField MvPolynomial Q484.Local

/-- A single correction shared by all frequencies incurs just one
joint height charge, independently of the index type. -/
theorem factorEnvelope {F Ξ I V : Type*} [Field F] [NumberField F] [Fintype I]
    (raw : Ξ → Matrix I I (MvPolynomial V F)) (corr : Matrix I I F)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A H : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ s, coefficientCost s b a ≤ H)
    (hfin : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace F) u i j (d : V →₀ ℕ),
      ‖w.embedding ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) :
    jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * corr.map C : Matrix I I (MvPolynomial V F)) i j).coeff d = z)
      ((B + H + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) :=
  corrected_family_envelope raw (fun _ => corr) B t c b a X Y A H hx ha hc hb ha'
    hbudget hfin hinf

end Q484.Criterion
