import Q484.Height.ColumnProduct
import Q484.Height.ColumnLinear
import Q484.JointCrystal.Coordinates

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Upper
noncomputable section
variable {I Γ : Type} [LinearOrder I] [Group Γ] {N p : ℕ}
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "C" => Col I (PairIndex I)

private theorem col_entry (h : p ∣ N) (σ : Γ →* CoordinateAut C N) (g : Γ) (i j : C) :
    LinearMap.toMatrix' (reduceRepresentation h σ g).toLinearMap i j =
      ZMod.castHom h (ZMod p) (σ g (Pi.single j 1) i) := by
  rw [LinearMap.toMatrix'_apply]
  change (((LinearMap.toMatrix' (σ g).toLinearMap).map
    (ZMod.castHom h (ZMod p))).mulVec (Pi.single j 1)) i = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, LinearMap.toMatrix'_apply]

set_option maxHeartbeats 1200000 in
theorem curve_column [Fact p.Prime] (h : p ∣ N)
    (ρ : Γ →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
    (τ : Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))
    (g : Γ) (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hs : ∀ z, (ρ g z).1 = z.1)
    (ht : ∀ X, (τ g X).1.map (ZMod.castHom h (ZMod p)) = X.1.map (ZMod.castHom h (ZMod p)) ∧
      (τ g X).2.map (ZMod.castHom h (ZMod p)) = A * X.2.map (ZMod.castHom h (ZMod p))) :
    let M := LinearMap.toMatrix' (reduceRepresentation h (columnProduct ρ τ) g).toLinearMap
    M .scalar .scalar = 1 ∧
      (∀ i j, pureColumn j → j ≠ .scalar → M i j = pureColMatrix A i j) ∧
      (∀ i, pureColumn i → M i .scalar = pureColMatrix A i .scalar) := by
  intro M
  let f := ZMod.castHom h (ZMod p)
  let z : C → C → ZMod N := fun j => Pi.single j 1
  have entry (i j : C) : M i j = f (columnProduct ρ τ g (z j) i) := col_entry h _ g i j
  have sc (j : C) : M .scalar j = f (z j .scalar) := by
    rw [entry]
    exact congrArg f ((congrArg Prod.fst (columnProduct_fst ρ τ g (z j))).trans (hs _))
  have fix (a b : Fin 2) (j : C) : M (.fixed a b) j = f (z j (.fixed a b)) := by
    rw [entry]
    have hh := (ht (splitPureCopies I (ZMod N) (z j)).2).1
    rw [← columnProduct_snd ρ τ g (z j)] at hh
    exact congrArg (fun X => X a b) hh
  have mov (a b : Fin 2) (j : C) :
      M (.moving a b) j = ∑ l, A a l * f (z j (.moving l b)) := by
    rw [entry]
    have hh := (ht (splitPureCopies I (ZMod N) (z j)).2).2
    rw [← columnProduct_snd ρ τ g (z j)] at hh
    exact congrArg (fun X => X a b) hh
  have zero (j : C) (hj : pureColumn j) (hne : j ≠ .scalar) :
      (columnSplit I N (columnProduct ρ τ g (z j))).1 = 0 := by
    rw [columnProduct_fst]
    have hz : (columnSplit I N (z j)).1 = 0 := by
      cases j <;> try contradiction
      all_goals simp only [pureColumn] at hj <;>
        simp [columnSplit, z, Pi.single_apply, Prod.ext_iff, funext_iff]
    rw [hz, map_zero]
  refine ⟨by simp [sc,z], ?_, ?_⟩
  · intro i j hj hne
    have hz := zero j hj hne
    cases i with
    | scalar => cases j <;> simp [sc,z,pureColMatrix,Pi.single_apply]
    | fixed a b => cases j <;> simp [fix,z,pureColMatrix,Pi.single_apply]
    | moving a b =>
      cases j <;> simp [mov,z,pureColMatrix,Pi.single_apply,Fin.sum_univ_two]
      rename_i u v
      fin_cases u <;> simp
    | center l =>
      have he : -(columnProduct ρ τ g (z j) (.center l)) = 0 :=
        congrArg (fun X : MOneCoords I (ZMod N) => X.2.2 l) hz
      rw [entry, neg_eq_zero.mp he, map_zero]
      cases j <;> simp only [pureColumn] at hj <;> first | contradiction | simp [pureColMatrix]
    | log l t =>
      have he : (-(columnProduct ρ τ g (z j) (.log l 0)),
          -(columnProduct ρ τ g (z j) (.log l 1))) = (0,0) :=
        congrArg (fun X : MOneCoords I (ZMod N) => X.2.1 l) hz
      simp only [Prod.mk.injEq, neg_eq_zero] at he
      rw [entry]
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, he.1, he.2, map_zero] <;>
        cases j <;> simp only [pureColumn] at hj <;> first | contradiction | simp [pureColMatrix]
  · intro i hi
    cases i <;> simp only [pureColumn] at hi <;> first | contradiction |
      simp [fix,mov,sc,z,pureColMatrix,Pi.single_apply]

variable {E : Type} [AddCommGroup E] [DistribMulAction Γ E]
theorem column_scalar (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
    (fixed : ∀ g : Γ, g • P = P) (b : killedBy N E ≃+ TorsionCoords I N)
    (g : Γ) (z : MOneCoords I (ZMod N)) :
    (columnLinear N P Q hQ fixed b g z).1 = z.1 := by
  rw [columnLinear_apply, column_formula]

end
end Q484.JointCrystal

