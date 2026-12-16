import Q484.Height.MarkedDivision

namespace Q484.Height

variable {E : Type*} [AddCommGroup E] (N : ℕ) (P Q : E)

def markedRepCoordinates (hQ : N • Q = P) (a : DivisionRep N P) :
    ZMod N × killedBy N E :=
  (a.1, ⟨a.2.val - a.1 • Q, by
    change N • (a.2.val - a.1 • Q) = 0
    rw [smul_sub, a.2.property, smul_comm N a.1, hQ, sub_self]⟩)

theorem markedRepCoordinates_eq_iff (hQ : N • Q = P) (a b : DivisionRep N P) :
    markedRepCoordinates N P Q hQ a = markedRepCoordinates N P Q hQ b ↔
      (divisionSetoid N P).r a b := by
  constructor
  · intro he
    have hc : (a.1 : ZMod N) = (b.1 : ZMod N) := congrArg Prod.fst he
    have hd : (N : ℤ) ∣ b.1 - a.1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, hc, sub_self]
    obtain ⟨t,ht⟩ := hd
    have ht' : b.1 = a.1 + t * N := by
      rw [mul_comm, ← ht]
      abel
    refine ⟨t, ht', ?_⟩
    have hy : a.2.val - a.1 • Q = b.2.val - b.1 • Q :=
      congrArg (fun z : ZMod N × killedBy N E => z.2.val) he
    calc
      b.2.val = (a.2.val - a.1 • Q) + b.1 • Q := (sub_add_cancel b.2.val (b.1 • Q)).symm.trans
        (congrArg (fun u => u + b.1 • Q) hy.symm)
      _ = a.2.val + t • P := by
        rw [ht', add_smul, mul_smul, natCast_zsmul, hQ]
        abel
  · rintro ⟨t,ht,hy⟩
    apply Prod.ext
    · change (a.1 : ZMod N) = (b.1 : ZMod N)
      rw [ht]
      simp
    · apply Subtype.ext
      change a.2.val - a.1 • Q = b.2.val - b.1 • Q
      rw [hy, ht, add_smul, mul_smul, natCast_zsmul, hQ]
      abel

/-- A chosen division point splits the marked division classes into a residue
and a torsion point. -/
noncomputable def markedCoordinates (hQ : N • Q = P) :
    MarkedDivision N P ≃ (ZMod N × killedBy N E) := by
  let f : MarkedDivision N P → ZMod N × killedBy N E :=
    Quotient.lift (markedRepCoordinates N P Q hQ)
      (fun a b => (markedRepCoordinates_eq_iff N P Q hQ a b).mpr)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v he
    exact Quotient.sound ((markedRepCoordinates_eq_iff N P Q hQ u v).mp he)
  · rintro ⟨c,z⟩
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective c
    have hy : N • (z.val + x • Q) = x • P := by
      rw [smul_add, show N • z.val = 0 from z.property, zero_add, smul_comm N x, hQ]
    refine ⟨Quotient.mk _ ⟨x,z.val + x • Q,hy⟩, Prod.ext rfl ?_⟩
    exact Subtype.ext (add_sub_cancel_right z.val (x • Q))

end Q484.Height
