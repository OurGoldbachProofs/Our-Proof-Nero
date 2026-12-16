import Q484.Height.CharacterPair

namespace Q484.Height
variable {I T : Type} [LinearOrder I] [AddCommGroup T] {N : ℕ} [Fact N.Prime]

/-- The value of the dual basis vector on a section of the elliptic
projection need not be prescribed. It cancels by subtraction. -/
theorem characterPair_from_dual (b : T ≃+ TorsionCoords I N)
    (e : ZMod N) (p : PairIndex I)
    (pair : T →+ ((ZMod N × (ZMod N × ZMod N)) →+ ZMod N))
    (elliptic : ∀ y w, pair y (0,w) = e * markDet ((b y).1 p.val.1) w)
    (toric : ∀ y, (b y).1 = 0 → pair y (1,0) = -(b y).2 p)
    (z z' : T) (u : ZMod N × ZMod N)
    (pure : (b z').1 = (b z).1) (dualMark : pair z' (1,u) = pair z (1,0))
    (x : ZMod N) (w : ZMod N × ZMod N) :
    characterPair e p (b z') x (w + x • u) = characterPair e p (b z) x w := by
  have h := toric (z' - z) (by rw [map_sub,Prod.fst_sub,pure,sub_self])
  rw [map_sub,AddMonoidHom.sub_apply,map_sub,Prod.snd_sub,Pi.sub_apply] at h
  have hd : pair z' (1,0) + e * markDet ((b z).1 p.val.1) u = pair z (1,0) := by
    rw [← pure,← elliptic,← map_add]
    simpa using dualMark
  have hz : (b z').2 p = (b z).2 p + e * markDet ((b z).1 p.val.1) u := by
    linear_combination h - hd
  unfold characterPair
  rw [pure,hz]
  simp only [markDet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Q484.Height
