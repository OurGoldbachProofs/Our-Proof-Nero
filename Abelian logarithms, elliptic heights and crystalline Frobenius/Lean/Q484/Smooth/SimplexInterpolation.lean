import Q484.Smooth.SimplexBasis
import Q484.Smooth.SimplexNodes
import Q484.Smooth.SimplexInverse
import Q484.Smooth.SimplexAffine

namespace Q484.Smooth
open Matrix MvPolynomial
noncomputable section

variable {d J N : ℕ} [NeZero N]

def simplexInterpolant (D : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ZMod N)
    (i : JetIndex d J) : MvPolynomial (Fin d) ℂ :=
  simplexAffine ((N : ℂ)⁻¹ • D) (-((N : ℂ)⁻¹ • (fun j => ((q j).val : ℂ)))) (simplexBasis i)

theorem simplexInterpolant_degree (D : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ZMod N)
    (i : JetIndex d J) : (simplexInterpolant D q i).totalDegree < J :=
  (simplexAffine_degree _ _ _).trans_lt (simplexBasis_degree i)

theorem simplexInterpolant_eval (M D : Matrix (Fin d) (Fin d) ℂ) (h : D * M = 1)
    (q : Fin d → ZMod N) (i j : JetIndex d J) :
    eval (simplexNode M q j) (simplexInterpolant D q i) = if i = j then 1 else 0 := by
  rw [simplexInterpolant, simplexAffine_eval, simplexNode_inverse M D h, simplexBasis_eval]

theorem simplexInterpolant_inverse (M D : Matrix (Fin d) (Fin d) ℂ) (h : D * M = 1)
    (q : Fin d → ZMod N) (i j : JetIndex d J) :
    (∑ a, simplexInverse (simplexInterpolant D q) i a * multiJetColumn J (simplexNode M q j) a) =
      if i = j then 1 else 0 :=
  simplexInverse_entry _ _ (simplexInterpolant_degree D q) (simplexInterpolant_eval M D h q) i j

end
end Q484.Smooth

