import Q484.Height.MarkedKummer

namespace Q484.Height

variable {I : Type} [LinearOrder I] {N : ℕ} [Fact N.Prime]

/-- Coordinates for the pairing with the dual of the p-th character
pushout, with the common orientation absorbed into e. -/
def characterPair (e : ZMod N) (p : PairIndex I) (z : TorsionCoords I N)
    (x : ZMod N) (w : ZMod N × ZMod N) : ZMod N :=
  e * markDet (z.1 p.val.1) w - x * z.2 p

theorem characterPair_action (e : ZMod N) (he : e ≠ 0)
    (z z' : TorsionCoords I N) (u : I → ZMod N × ZMod N)
    (invariant : ∀ (p : PairIndex I) (x : ZMod N) (w : ZMod N × ZMod N),
      characterPair e p z' x (w + x • u p.val.2) = characterPair e p z x w) :
    z' = (z.1,fun p => z.2 p + e * markDet (z.1 p.val.1) (u p.val.2)) := by
  have hv : z'.1 = z.1 := by
    funext i
    let p : PairIndex I := ⟨(i,i),le_rfl⟩
    apply Prod.ext
    · apply mul_left_cancel₀ he
      simpa [characterPair,p,markDet] using invariant p 0 (0,1)
    · apply mul_left_cancel₀ he
      simpa [characterPair,p,markDet] using invariant p 0 (1,0)
  refine Prod.ext hv ?_
  funext p
  have h := invariant p 1 0
  simp only [characterPair,hv,one_smul,zero_add,one_mul] at h
  have hz : markDet (z.1 p.val.1) (0 : ZMod N × ZMod N) = 0 := by simp [markDet]
  rw [hz,mul_zero,zero_sub] at h
  change z'.2 p = z.2 p + e * markDet (z.1 p.val.1) (u p.val.2)
  linear_combination -h

end Q484.Height
