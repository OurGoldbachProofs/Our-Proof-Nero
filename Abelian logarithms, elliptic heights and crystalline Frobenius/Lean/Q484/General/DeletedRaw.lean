import Q484.Smooth.GlobalShiftLetter
import Q484.Arch.ShiftedJet
import Q484.Local.Boundary

namespace Q484.General
open Q484.Smooth Q484.Arch Q484.Local
variable {F G : Type} [DecidableEq G] {d J : ℕ}

def deleteRaw [Zero F] (bad : Finset G)
    (raw : Matrix (JetIndex d J × G) (JetIndex d J × G) F) :
    Matrix (JetIndex d J × G) (JetIndex d J × G) F :=
  fun i j => if i.2 ∈ bad then 0 else raw i j

theorem deleteRaw_rank [Field F] [Fintype G] (bad : Finset G)
    (raw : Matrix (JetIndex d J × G) (JetIndex d J × G) F) :
    (raw - deleteRaw bad raw).rank ≤ bad.card * Fintype.card (JetIndex d J) := by
  classical
  let rows := (Finset.univ (α := JetIndex d J)) ×ˢ bad
  have hc : rows.card = bad.card * Fintype.card (JetIndex d J) := by
    simp [rows, Nat.mul_comm]
  rw [← hc, ← Matrix.rank_transpose]
  apply offBox_rank
  intro i hi j
  have hn : i.2 ∉ bad := fun h => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Matrix.transpose_apply, Matrix.sub_apply]
  simp [deleteRaw, hn]

theorem deleteRaw_shiftedJet [Zero F] (J : ℕ) (bad : Finset G) (p : Equiv.Perm G)
    (a : G → (Fin d → ℕ) → F) :
    deleteRaw bad (shiftedJet (jetIndices d J) (globalJetOrder G d J) p a) =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) p
        (fun i k => if p i ∈ bad then 0 else a i k) := by
  ext y x : 1
  simp only [deleteRaw, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  by_cases he : y.2 = p x.2
  · by_cases hb : p x.2 ∈ bad <;> simp [he, hb]
  · simp [he]

theorem deleteRaw_shiftedJet_one [Zero F] (J : ℕ) (bad : Finset G)
    (a : G → (Fin d → ℕ) → F) :
    deleteRaw bad (shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 a) =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) 1
        (fun i k => if i ∈ bad then 0 else a i k) :=
  deleteRaw_shiftedJet J bad 1 a

end Q484.General
