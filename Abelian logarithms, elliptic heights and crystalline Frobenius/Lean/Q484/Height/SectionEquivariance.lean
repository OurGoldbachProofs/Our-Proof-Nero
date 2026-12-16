import Q484.Height.SectionPair

namespace Q484.Height

variable {Γ A M T : Type} [Group Γ] [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
  [DistribMulAction Γ A] [DistribMulAction Γ M] [DistribMulAction Γ T]
  (N : ℕ) (P q : A) (hq : N • q = P) (base : ∀ g : Γ, g • P = P)
  (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
  (z : killedBy N T →+ killedBy N M)

def divisionJump (g : Γ) : killedBy N A :=
  ⟨g • q - q, by
    change N • (g • q - q) = 0
    rw [smul_sub, ← smul_comm g N, hq, base, sub_self]⟩

theorem sectionPair_equivariant
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (weil : ∀ (g : Γ) a b, torsionTranslate N g (e a b) =
      e (torsionTranslate N g a) (torsionTranslate N g b))
    (shift : ∀ (g : Γ) y, z (torsionTranslate N g y) =
      torsionTranslate N g (z y) +
        e (torsionProjection N p (torsionTranslate N g y)) (divisionJump N P q hq base g))
    (g : Γ) (y : killedBy N T) (d : MarkedDivision N P) :
    sectionPair N P q hq p e z (torsionTranslate N g y) (markedTranslate N P base g d) =
      torsionTranslate N g (sectionPair N P q hq p e z y d) := by
  refine Quotient.inductionOn d ?_
  intro a
  let b : DivisionRep N P := ⟨a.1, divisionTranslate N P a.1 base g a.2⟩
  have hd : divisionResidual N P q hq b =
      torsionTranslate N g (divisionResidual N P q hq a) + a.1 • divisionJump N P q hq base g := by
    apply Subtype.ext
    change g • a.2.val - a.1 • q =
      g • (a.2.val - a.1 • q) + a.1 • (g • q - q)
    rw [smul_sub,smul_sub,smul_comm g a.1]
    abel
  have hp : torsionProjection N p (torsionTranslate N g y) =
      torsionTranslate N g (torsionProjection N p y) := Subtype.ext (comm g y.val)
  have ht (v w : killedBy N M) : torsionTranslate N g (v - a.1 • w) =
      torsionTranslate N g v - a.1 • torsionTranslate N g w := by
    apply Subtype.ext
    change g • (v.val - a.1 • w.val) = g • v.val - a.1 • g • w.val
    rw [smul_sub,smul_comm g a.1]
  change sectionPair N P q hq p e z (torsionTranslate N g y) (Quotient.mk _ b) = _
  rw [sectionPair_apply,sectionPair_apply,hd,map_add,map_zsmul,shift,ht,weil,hp]
  change _ - a.1 • (_ + _) = _
  rw [smul_add]
  abel

end Q484.Height
