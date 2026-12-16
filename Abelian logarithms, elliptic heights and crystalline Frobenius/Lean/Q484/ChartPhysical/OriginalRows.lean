import Q484.ChartPhysical.OriginalGrid

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
variable {n N J L bits cc : ℕ} [NeZero N] {F I : Type} [Field F]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)
local notation "X" => JetIndex d J × G
local notation "Y" => JetIndex d J × FullGrid (Fin n) N

def OriginalRows (L bits cc : ℕ) (R P T W B a : ℝ)
    (τ : F →+* ℂ) (perm : Equiv.Perm (FullGrid (Fin n) N))
    (v : Fin d → Fin d → ℂ) (raw : I → Matrix Y Y F) (corr : Matrix Y Y F) : Prop :=
    let point := fun y : G => Q484.FourierCut.gridPoint (flattenOne n N (perm y.toAdd))
    let V := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    let s := frameLog d N J B
    ∃ U : Matrix (JetIndex d J × (Fin d → Fin N)) X ℂ, U * V = 1 ∧ V * U = 1 ∧
      (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*s)) ∧ (∀ i j, ‖V i j‖ ≤ Real.exp (J*s)) ∧
      ∀ w, OriginalBox L bits cc R P T W («d» := d) («G» := G) a (Real.exp (3*J*s)) (Real.exp (J*s))
        ((raw w*corr).map τ) U V

private theorem changeIndex {A : Type} (f g : Fintype A) (e e' : DecidableEq A)
    (raw corr : Matrix A A F) :
    (letI := f; raw * corr) = (letI := g; raw * corr) ∧
    (letI := f; letI := e; ((1-corr).rank,Fintype.card A)) =
    (letI := g; letI := e'; ((1-corr).rank,Fintype.card A)) := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim e e'
  exact ⟨rfl,rfl⟩

theorem originalRows {R P T W B a : ℝ}
    (τ : F →+* ℂ) (perm : Equiv.Perm (FullGrid (Fin n) N))
    (v : Fin d → Fin d → ℂ) (good : Matrix Y Y F → Prop)
    (raw : I → Matrix Y Y F) (corr : Matrix Y Y F)
    (grid : OriginalGrid L bits cc R P T W B a τ perm v good)
    (hr : ∀ w, good (raw w))
    (hc : ((1-corr).rank : ℝ) * R^31 ≤ (Fintype.card Y:ℝ) * (2*(cc:ℝ)))
    (ha : ∀ w i j, ‖τ ((raw w*corr) i j)‖ ≤ a) :
    OriginalRows L bits cc R P T W B a τ perm v raw corr := by
  obtain ⟨U,hi,hj,hU,hV,run⟩ := grid
  refine ⟨U,hi,hj,hU,hV,?_⟩
  intro w
  obtain ⟨he,hp⟩ := changeIndex (A := Y) (inferInstance : Fintype Y) (inferInstance : Fintype X)
    (inferInstance : DecidableEq Y) (inferInstance : DecidableEq X) (raw w) corr
  have hrank := congrArg Prod.fst hp
  have hcard := congrArg Prod.snd hp
  dsimp only at hrank hcard
  rw [hrank,hcard] at hc
  have hsize := ha w
  rw [he] at hsize ⊢
  exact run (raw w) corr (hr w) hc hsize

#print axioms originalRows
end Q484.ChartPhysical
