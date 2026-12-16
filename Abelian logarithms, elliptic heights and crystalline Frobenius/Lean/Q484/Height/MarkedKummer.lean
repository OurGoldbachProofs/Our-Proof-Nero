import Q484.Height.MarkedCoordinates
import Q484.Height.DivisionCocycle
import Q484.Height.PureCopies

namespace Q484.Height

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P)

abbrev TorsionCoords (I : Type) [LinearOrder I] (N : ℕ) :=
  (I → ZMod N × ZMod N) × (PairIndex I → ZMod N)

noncomputable def mOneBasis (hQ : N • Q = P) (b : killedBy N E ≃+ TorsionCoords I N) :
    MarkedDivision N P ≃ MOneCoords I (ZMod N) :=
  (markedCoordinates N P Q hQ).trans ((Equiv.refl _).prodCongr b.toEquiv)

theorem mOneBasis_action (b : killedBy N E ≃+ TorsionCoords I N)
    (e n : ZMod N) (g : Γ) (u : I → ZMod N × ZMod N)
    (linear : ∀ z, b (torsionTranslate N g z) =
      ((b z).1,fun p => (b z).2 p + e * markDet ((b z).1 p.val.1) (u p.val.2)))
    (translation : ∀ i, (b (divisionCocycle N P Q hQ fixed g)).1 i =
      (n * (u i).1,n * (u i).2)) :
    ∃ c : PairIndex I → ZMod N, ∀ y,
      mOneBasis N P Q hQ b (markedTranslate N P fixed g y) =
        mOneAct e n u c (mOneBasis N P Q hQ b y) := by
  let d := divisionCocycle N P Q hQ fixed g
  refine ⟨(b d).2,fun y => ?_⟩
  refine Quotient.inductionOn y ?_
  intro a
  let z := (markedRepCoordinates N P Q hQ a).2
  let a' : DivisionRep N P := ⟨a.1,divisionTranslate N P a.1 fixed g a.2⟩
  have he : (markedRepCoordinates N P Q hQ a').2 =
      torsionTranslate N g z + a.1 • d := by
    apply Subtype.ext
    exact divisionRepresentative g a.1 a.2.val Q
  change ((a.1 : ZMod N),b (markedRepCoordinates N P Q hQ a').2) =
    mOneAct e n u (b d).2 ((a.1 : ZMod N),b z)
  rw [he,map_add,map_zsmul,linear]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change (b z).1 i + a.1 • (b d).1 i = markShift n (a.1 : ZMod N) ((b z).1 i) (u i)
    have hd : (b d).1 i = (n * (u i).1,n * (u i).2) := translation i
    rw [hd]
    apply Prod.ext <;> simp [markShift,zsmul_eq_mul] <;> ring
  · funext p
    change (b z).2 p + e * markDet ((b z).1 p.val.1) (u p.val.2) +
      a.1 • (b d).2 p = markCentral e (a.1 : ZMod N) ((b z).2 p) ((b d).2 p)
        ((b z).1 p.val.1) (u p.val.2)
    rw [zsmul_eq_mul,markCentral]

end Q484.Height
