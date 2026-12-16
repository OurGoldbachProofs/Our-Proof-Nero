import Q484.Height.MarkedReduction
import Q484.Height.MarkedCoordinates
import Q484.Height.DivisionCocycle

namespace Q484.Height

variable {E Γ : Type*} [AddCommGroup E] (l m : ℕ) (P Q : E) (hQ : (l*m) • Q = P)

def reduceKilledBy (z : killedBy (l*m) E) : killedBy l E :=
  ⟨m • z.val,by
    change l • m • z.val = 0
    rw [← mul_smul]
    exact z.property⟩

theorem reduceMarked_coordinates (z : MarkedDivision (l*m) P) :
    markedCoordinates l P (m • Q) (by rw [← mul_smul,hQ]) (reduceMarked l m P z) =
      (ZMod.castHom (dvd_mul_right l m) (ZMod l)
        (markedCoordinates (l*m) P Q hQ z).1,
        reduceKilledBy l m (markedCoordinates (l*m) P Q hQ z).2) := by
  refine Quotient.inductionOn z ?_
  intro a
  apply Prod.ext
  · change (a.1 : ZMod l) = ZMod.castHom (dvd_mul_right l m) (ZMod l) (a.1 : ZMod (l*m))
    rw [map_intCast]
  · apply Subtype.ext
    change m • a.2.val - a.1 • m • Q = m • (a.2.val - a.1 • Q)
    rw [smul_sub,smul_comm m a.1]

variable [Group Γ] [DistribMulAction Γ E]

theorem reduceMarked_cocycle (fixed : ∀ g : Γ, g • P = P) (g : Γ) :
    divisionCocycle l P (m • Q) (by rw [← mul_smul,hQ]) fixed g =
      reduceKilledBy l m (divisionCocycle (l*m) P Q hQ fixed g) := by
  apply Subtype.ext
  change g • m • Q - m • Q = m • (g • Q - Q)
  rw [smul_sub,smul_comm g m]

end Q484.Height
