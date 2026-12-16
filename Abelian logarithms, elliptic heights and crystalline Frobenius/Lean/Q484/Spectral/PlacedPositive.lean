import Q484.Spectral.SystemIncidence
import Q484.Spectral.SystemZero
import Q484.Spectral.Nonnegative

namespace Q484.Spectral
open scoped Classical

variable {S I : Type} [Fintype S] [Fintype I] (G : OrdinarySystem S)
  (p : I → S) (D : I → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ)

theorem OrdinarySystem.placedOneLe (hT : T ≠ 0) : 1 ≤ G.placed p D T := by
  have h : incidenceTensor p D T ≠ 0 := by
    intro he
    apply hT
    funext x
    simpa [incidenceTensor] using congrFun he (incidenceEquiv p D x)
  exact ordinary_one_le _ h (G.value (incidenceBasis p D)) (G.value (fun _ => Unit))
    (G.mono _ _) G.unit

theorem OrdinarySystem.placedPositive (hT : T ≠ 0) : 0 < G.placed p D T :=
  zero_lt_one.trans_le (G.placedOneLe p D T hT)

theorem OrdinarySystem.placedZero (hT : T = 0) : G.placed p D T = 0 := by
  subst T
  exact G.zero (incidenceBasis p D)

end Q484.Spectral
