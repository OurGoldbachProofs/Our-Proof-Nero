import Q484.Spectral.LatticeLocalValue
import Q484.Spectral.SweepCells

namespace Q484.Spectral
open Real
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J : Type} {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

abbrev latticeSiteAlphabet (P : J → FixedPorts r R) (s : Fin r) :=
  ∀ a : {a // s ∈ (P a).sites}, ZMod (P a.val).m

def latticeCellEquiv : (∀ s, latticeSiteAlphabet P s) ≃
    cellRows c × (∀ a, ZMod (P a).m) where
  toFun z := (fun a j => z j.val ⟨a, (Finset.mem_erase.mp j.property).2⟩,
    fun a => z (c.star a) ⟨a, c.mem a⟩)
  invFun v s a := if h : s = c.star a.val then v.2 a.val
    else v.1 a.val ⟨s, Finset.mem_erase.mpr ⟨h, a.property⟩⟩
  left_inv z := by
    funext s a
    dsimp
    split
    · rename_i h
      obtain ⟨a, ha⟩ := a
      change s = c.star a at h
      subst s
      rfl
    · rfl
  right_inv v := by
    apply Prod.ext
    · funext a j
      dsimp
      rw [ite_eq_right (Finset.mem_erase.mp j.property).1]
    · funext a
      simp

def latticeCellArray (V : CellArray c ℝ) (z : ∀ s, latticeSiteAlphabet P s) : ℂ :=
  V (latticeCellEquiv c z).1 (latticeCellEquiv c z).2

def latticeCellFamily (E Z G : CellArray c ℝ) (_ : Fin r → Fin R) (_ : Fin (R^3))
    (j : Fin 3) := latticeCellArray c (if j = 1 then E else if j = 2 then G else Z)

theorem latticeCellArray_entry (V : CellArray c ℝ) (x : cellRows c)
    (y : ∀ a, ZMod (P a).m) :
    latticeCellArray c V ((latticeCellEquiv c).symm (x,y)) = (V x y : ℂ) := by
  simp only [latticeCellArray, Equiv.apply_symm_apply]

variable [Fintype J]

def latticeCellCost (Q : OrdinarySystem (Fin r)) (t : ℝ) (V : CellArray c ℝ) :=
  t * (log (Q.value (latticeSiteAlphabet P) (latticeCellArray c V)) / log 2)

theorem latticeCellSingle (E Z G : CellArray c ℝ)
    (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)
    (M A : ℝ)
    (hE : E ≠ 0 → ∀ z, latticeCellCost c (Q z) (t z) E ≤ A)
    (hZ : Z ≠ 0 → ∀ z, latticeCellCost c (Q z) (t z) Z ≤ M)
    (hG : G ≠ 0 → ∀ z, latticeCellCost c (Q z) (t z) G ≤ A) :
    ∀ z i j, latticeCellFamily c E Z G z i j ≠ 0 →
      t z * (log ((Q z).value (latticeSiteAlphabet P)
        (latticeCellFamily c E Z G z i j)) / log 2) ≤ if j = 0 then M else A := by
  have hn (V : CellArray c ℝ) (h : latticeCellArray c V ≠ 0) : V ≠ 0 := by
    intro hv
    apply h
    funext z
    simp [latticeCellArray, hv]
  intro z i j h
  fin_cases j
  · exact hZ (hn Z h) z
  · exact hE (hn E h) z
  · exact hG (hn G h) z

end
end Q484.Spectral
