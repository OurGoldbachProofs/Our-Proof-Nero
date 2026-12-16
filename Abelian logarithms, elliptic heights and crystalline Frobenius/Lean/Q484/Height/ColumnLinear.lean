import Q484.Height.MarkedKummer
import Q484.Height.MarkedBasis

namespace Q484.Height
noncomputable section

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P) (b : killedBy N E ≃+ TorsionCoords I N)

def columnBasis (hQ : N • Q = P) (b : killedBy N E ≃+ TorsionCoords I N) :
    MarkedDivision N P ≃ MOneCoords I (ZMod N) :=
  (markedCoordinates N P Q hQ).trans ((Equiv.refl _).prodCongr b.toEquiv)

theorem columnBasis_prime [Fact N.Prime] :
    columnBasis N P Q hQ b = mOneBasis N P Q hQ b := rfl

theorem column_formula (g : Γ) (x : MOneCoords I (ZMod N)) :
    markedInBasis N P fixed (columnBasis N P Q hQ b) g x =
      (x.1, b (torsionTranslate N g (b.symm x.2)) +
        x.1 • b (divisionCocycle N P Q hQ fixed g)) := by
  let B := columnBasis N P Q hQ b
  obtain ⟨y, rfl⟩ := B.surjective x
  change B (markedTranslate N P fixed g (B.symm (B y))) = _
  rw [B.symm_apply_apply]
  refine Quotient.inductionOn y ?_
  intro a
  let z := (markedRepCoordinates N P Q hQ a).2
  let a' : DivisionRep N P := ⟨a.1, divisionTranslate N P a.1 fixed g a.2⟩
  let d := divisionCocycle N P Q hQ fixed g
  have he : (markedRepCoordinates N P Q hQ a').2 =
      torsionTranslate N g z + a.1 • d :=
    Subtype.ext (divisionRepresentative g a.1 a.2.val Q)
  change ((a.1 : ZMod N), b (markedRepCoordinates N P Q hQ a').2) =
    ((a.1 : ZMod N), b (torsionTranslate N g (b.symm (b z))) + (a.1 : ZMod N) • b d)
  rw [he, map_add, map_zsmul, b.symm_apply_apply, Int.cast_smul_eq_zsmul]

private def columnAdd (g : Γ) : MOneCoords I (ZMod N) →+ MOneCoords I (ZMod N) :=
  AddMonoidHom.mk' (markedInBasis N P fixed (columnBasis N P Q hQ b) g) (by
    intro x y
    have ht (v w : killedBy N E) :
        torsionTranslate N g (v+w) = torsionTranslate N g v + torsionTranslate N g w :=
      Subtype.ext (smul_add g v.val w.val)
    simp only [column_formula N P Q hQ fixed b g]
    simp only [Prod.fst_add, Prod.snd_add, map_add, ht, add_smul, Prod.mk_add_mk]
    congr 1
    abel)

def columnLinear :
    Γ →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)) where
  toFun g :=
    { toEquiv := markedInBasis N P fixed (columnBasis N P Q hQ b) g
      map_add' := (columnAdd N P Q hQ fixed b g).map_add
      map_smul' := ((columnAdd N P Q hQ fixed b g).toZModLinearMap N).map_smul }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun r : Equiv.Perm (MOneCoords I (ZMod N)) => r x)
      (map_one (markedInBasis N P fixed (columnBasis N P Q hQ b)))
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun r : Equiv.Perm (MOneCoords I (ZMod N)) => r x)
      (map_mul (markedInBasis N P fixed (columnBasis N P Q hQ b)) g k)

theorem columnLinear_apply (g : Γ) (x : MOneCoords I (ZMod N)) :
    columnLinear N P Q hQ fixed b g x =
      markedInBasis N P fixed (columnBasis N P Q hQ b) g x := rfl

end
end Q484.Height


