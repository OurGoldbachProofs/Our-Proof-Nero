import Q484.Spectral.SweepChamber

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {A : Type} (P : A → FixedPorts r R)

/-- A cell has one node for all indices. Checks retain both the index
and the lattice coordinate, even when their positions coincide. -/
abbrev SweepNode := Fin (R^3) ×
  ((Fin r → Fin R) ⊕ (Σ a : A, ↥(reachedChecks R (P a).sites)))

variable {P} {g : Fin r → ℝ} (c : PortChoice P g)

def sweepCellNode (k : Fin (R^3)) (o : Fin r → Fin R) : SweepNode P := (k,.inl o)

def sweepCheckNode (k : Fin (R^3)) (a : A)
    (y : ↥(reachedChecks R (P a).sites)) : SweepNode P := (k,.inr ⟨a,y⟩)

/-- Strictly decreasing projection, with the check before the cell in
case of equality. The last coordinate only breaks remaining ties. -/
def sweepKey (z : SweepNode P) : ℝ ×ₗ ℕ :=
  match z.2 with
  | .inl o => toLex (-latticePoint g 0 (fun i => (o i).val), 1)
  | .inr ⟨a,y⟩ => toLex (g (c.star a) - latticePoint g 0 y.val, 0)

inductive SweepEdge (c : PortChoice P g) : SweepNode P → SweepNode P → Prop where
  | input (k : Fin (R^3)) (o : Fin r → Fin R) (a : A)
      (y : ↥(reachedChecks R (P a).sites)) (h : y.val = checkAt (c.star a) o) :
      SweepEdge c (sweepCheckNode k a y) (sweepCellNode k o)
  | output (k : Fin (R^3)) (o : Fin r → Fin R) (a : A)
      (y : ↥(reachedChecks R (P a).sites)) (j : Fin r)
      (hj : j ∈ (P a).sites) (hne : j ≠ c.star a) (h : y.val = checkAt j o) :
      SweepEdge c (sweepCellNode k o) (sweepCheckNode k a y)

theorem sweepKey_strict {u v : SweepNode P} (h : SweepEdge c u v) :
    sweepKey c u < sweepKey c v := by
  cases h with
  | input k o a y h =>
    simp only [sweepKey, sweepCellNode, sweepCheckNode, h, latticePoint_checkAt]
    rw [show g (c.star a) -
      (latticePoint g 0 (fun i => (o i).val) + g (c.star a)) =
      -latticePoint g 0 (fun i => (o i).val) by ring]
    exact Prod.Lex.right _ (by decide)
  | output k o a y j hj hne h =>
    simp only [sweepKey, sweepCellNode, sweepCheckNode, h, latticePoint_checkAt]
    exact Prod.Lex.left _ _ (by linarith [c.largest a j hj hne])

private theorem finiteKeyOrder {I B : Type} [Fintype I] [LinearOrder B] (f : I → B) :
    ∃ seq : Fin (Fintype.card I) ≃ I, ∀ i j, f i < f j → seq.symm i < seq.symm j := by
  let key : I → B ×ₗ Fin (Fintype.card I) := fun i => toLex (f i, Fintype.equivFin I i)
  have inj : Function.Injective key := by
    intro i j h
    exact (Fintype.equivFin I).injective (congrArg (fun z => (ofLex z).2) h)
  let _ : LinearOrder I := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq (α := I) rfl
  refine ⟨e.toEquiv, fun i j h => ?_⟩
  apply e.symm.strictMono (a := i) (b := j)
  exact (show key i < key j from Prod.Lex.left _ _ h)

theorem sweepOrder [Fintype A] :
    ∃ seq : Fin (Fintype.card (SweepNode P)) ≃ SweepNode P,
      ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v := by
  obtain ⟨seq, h⟩ := finiteKeyOrder (sweepKey c)
  exact ⟨seq, fun u v h' => h u v (sweepKey_strict c h')⟩

end
end Q484.Spectral
