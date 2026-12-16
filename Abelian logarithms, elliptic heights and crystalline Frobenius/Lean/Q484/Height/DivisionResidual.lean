import Q484.Height.DualFibre

namespace Q484.Height

variable {A : Type} [AddCommGroup A] (N : ℕ) (P q : A) (hq : N • q = P)

def divisionResidual (a : DivisionRep N P) : killedBy N A :=
  ⟨a.2.val - a.1 • q, by
    change N • (a.2.val - a.1 • q) = 0
    rw [smul_sub, a.2.property, smul_comm N a.1, hq, sub_self]⟩

theorem divisionResidual_rel (a b : DivisionRep N P) (h : (divisionSetoid N P).r a b) :
    divisionResidual N P q hq a = divisionResidual N P q hq b := by
  obtain ⟨t,ht,hy⟩ := h
  apply Subtype.ext
  change a.2.val - a.1 • q = b.2.val - b.1 • q
  rw [hy,ht,add_smul,mul_smul,natCast_zsmul,hq]
  abel

theorem divisionResidual_add (a b : DivisionRep N P) :
    divisionResidual N P q hq (addDivisionRep N P a b) =
      divisionResidual N P q hq a + divisionResidual N P q hq b := by
  apply Subtype.ext
  change a.2.val + b.2.val - (a.1 + b.1) • q =
    a.2.val - a.1 • q + (b.2.val - b.1 • q)
  rw [add_smul]
  abel

theorem divisionResidual_pure (t : killedBy N A) :
    divisionResidual N P q hq ⟨0,t.val,by rw [zero_smul]; exact t.property⟩ = t := by
  apply Subtype.ext
  change t.val - (0 : ℤ) • q = t.val
  simp

theorem divisionResidual_lift :
    divisionResidual N P q hq ⟨1,q,by rw [hq,one_smul]⟩ = 0 := by
  apply Subtype.ext
  change q - (1 : ℤ) • q = 0
  simp

end Q484.Height

