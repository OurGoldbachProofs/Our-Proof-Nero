import Q484.Height.PureCopies

namespace Q484.Height
variable {I K : Type} [LinearOrder I] [Field K]
  (a : I → K × K) (L : (I → K × K) →ₗ[K] (PairIndex I → K)) (b : PairIndex I → K)

def centralShear : Equiv.Perm (MOneCoords I K) where
  toFun y := (y.1, y.2.1 + y.1 • a, y.2.2 + L y.2.1 + y.1 • b)
  invFun y := (y.1, y.2.1 - y.1 • a, y.2.2 - y.1 • b - L (y.2.1 - y.1 • a))
  left_inv y := by simp
  right_inv y := by simp

def shearChange (e n : K) (u : I → K × K) (p : PairIndex I) : K :=
  n * L u p - e * markDet (a p.val.1) (u p.val.2)

theorem centralShear_action (e n : K) (u : I → K × K) (c : PairIndex I → K)
    (y : MOneCoords I K) :
    centralShear a L b (mOneAct e n u c y) =
      mOneAct e n u (c + shearChange a L e n u) (centralShear a L b y) := by
  rcases y with ⟨x,v,z⟩
  have shift : (fun i => markShift n x (v i) (u i)) = v + (n*x) • u := by
    funext i
    rfl
  simp only [centralShear, Equiv.coe_fn_mk, mOneAct, shift, map_add, map_smul]
  ext p <;> simp [markShift, markCentral, shearChange, markDet] <;> ring

theorem centralShear_conjugate (e n : K) (u : I → K × K) (c : PairIndex I → K)
    (y : MOneCoords I K) :
    centralShear a L b (mOneAct e n u c ((centralShear a L b).symm y)) =
      mOneAct e n u (c + shearChange a L e n u) y := by
  rw [centralShear_action, Equiv.apply_symm_apply]

theorem centralShear_full {G : Type} (ρ : G → Equiv.Perm (MOneCoords I K))
    (e n : K) (full : ∀ u c, ∃ g, ∀ y, ρ g y = mOneAct e n u c y)
    (u : I → K × K) (c : PairIndex I → K) :
    ∃ g, ∀ y, centralShear a L b (ρ g ((centralShear a L b).symm y)) =
      mOneAct e n u c y := by
  obtain ⟨g,hg⟩ := full u (c - shearChange a L e n u)
  exact ⟨g, fun y => by rw [hg, centralShear_conjugate, sub_add_cancel]⟩

end Q484.Height