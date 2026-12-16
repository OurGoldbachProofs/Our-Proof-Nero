import Q484.Spectral.LatticeEdges
import Q484.Spectral.SweepFrontierStage

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)

abbrev latticeFrontierWords (k : ℕ) :=
  frontierWords (latticeStart c seq) (latticeStop c seq) (fun e => ZMod (P e.1).m) k

abbrev latticeCut (k : ℕ) := frontier (latticeStart c seq) (latticeStop c seq) k

include ord in
theorem latticeInput_mem (e : LatticeEdge P) (hj : e.2.2.2.val ≠ c.star e.1)
    (hy : e.2.2.1.val ∈ freeChecks R (P e.1).sites e.2.2.2.val) :
    latticeStart c seq e ≤ 0 ∧ 0 < latticeStop c seq e := by
  have := (latticeStart_zero c seq e).mpr ⟨hj,hy⟩
  have := latticeStart_lt_stop c seq e ord
  omega

include ord in
theorem latticeOutput_mem (e : LatticeEdge P) (hj : e.2.2.2.val = c.star e.1)
    (hy : e.2.2.1.val ∈ freeChecks R (P e.1).sites e.2.2.2.val) :
    latticeStart c seq e ≤ n ∧ n < latticeStop c seq e := by
  have := (latticeStop_last c seq e).mpr ⟨hj,hy⟩
  have := latticeStart_lt_stop c seq e ord
  omega

theorem latticeInput_info (e : latticeCut c seq 0) :
    e.val.2.2.2.val ≠ c.star e.val.1 ∧
    e.val.2.2.1.val ∈ freeChecks R (P e.val.1).sites e.val.2.2.2.val :=
  (latticeStart_zero c seq _).mp (Nat.eq_zero_of_le_zero e.property.1)

theorem latticeOutput_info (e : latticeCut c seq n) :
    e.val.2.2.2.val = c.star e.val.1 ∧
    e.val.2.2.1.val ∈ freeChecks R (P e.val.1).sites (c.star e.val.1) := by
  have h := (latticeStop_last c seq e.val).mp
    (le_antisymm (latticeStop_le c seq _) (Nat.succ_le_of_lt e.property.2))
  exact ⟨h.1, h.1 ▸ h.2⟩

def latticeInputEdge (a : A) (k : Fin (R^3)) (j : ↥((P a).sites.erase (c.star a)))
    (y : ↥(freeChecks R (P a).sites j.val)) : latticeCut c seq 0 :=
  ⟨⟨a,k,⟨y.val,(Finset.mem_sdiff.mp y.property).1⟩,⟨j.val,(Finset.mem_erase.mp j.property).2⟩⟩,
    latticeInput_mem c seq ord _ (Finset.mem_erase.mp j.property).1 y.property⟩

def latticeOutputEdge (a : A) (k : Fin (R^3))
    (y : ↥(freeChecks R (P a).sites (c.star a))) : latticeCut c seq n :=
  ⟨⟨a,k,⟨y.val,(Finset.mem_sdiff.mp y.property).1⟩,⟨c.star a,c.mem a⟩⟩,
    latticeOutput_mem c seq ord _ rfl y.property⟩

def latticeFrontierInputs : latticeFrontierWords c seq 0 ≃ latticeInputs (chamberPorts P c) where
  toFun x a k j y := x (latticeInputEdge c seq ord a k j y)
  invFun x e := x e.val.1 e.val.2.1
    ⟨e.val.2.2.2.val, Finset.mem_erase.mpr ⟨(latticeInput_info c seq e).1,e.val.2.2.2.property⟩⟩
    ⟨e.val.2.2.1.val,(latticeInput_info c seq e).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def latticeFrontierOutputs : latticeFrontierWords c seq n ≃ latticeOutputs (chamberPorts P c) where
  toFun x a k y := x (latticeOutputEdge c seq ord a k y)
  invFun x e := x e.val.1 e.val.2.1 ⟨e.val.2.2.1.val,(latticeOutput_info c seq e).2⟩
  left_inv x := by
    funext e
    have hj := (latticeOutput_info c seq e).1
    rcases e with ⟨⟨a,k,y,⟨j,hj'⟩⟩,he⟩
    change j = c.star a at hj
    subst j
    rfl
  right_inv _ := rfl

end
end Q484.Spectral
