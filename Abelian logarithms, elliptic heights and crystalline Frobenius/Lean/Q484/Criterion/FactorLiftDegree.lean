import Q484.Local.WholeDegree

namespace Q484.Criterion
open MvPolynomial

theorem factorLiftDegree {F I V : Type*} [Field F] [Fintype I]
    (raw : Matrix I I (MvPolynomial V F)) (corr lift : Matrix I I F)
    {d : ℕ} (hd : ∀ i j, (raw i j).totalDegree ≤ d) (i j : I) :
    ((raw * corr.map C + lift.map C : Matrix I I (MvPolynomial V F)) i j).totalDegree ≤ d := by
  exact Q484.Local.wholeDegree raw corr lift hd i j

end Q484.Criterion
