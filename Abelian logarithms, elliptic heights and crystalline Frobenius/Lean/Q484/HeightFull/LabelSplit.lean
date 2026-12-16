import Q484.Height.ColumnGalois

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
variable {I G : Type} [Group G] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N p : ℕ} [Fact p.Prime]

theorem label_word_one (h : p ∣ N) (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (g : G) (A : Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) (ZMod p))
    (hw : ∀ x, reduceRepresentation h (wordRepresentation 1 σ) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) 1 => ∏ t, A (i t) (j t)).mulVec x)
    (x : Col I (PairIndex I) → ZMod p) :
    reduceRepresentation h σ g x = A.mulVec x := by
  have hm : LinearMap.toMatrix' (reduceRepresentation h σ g).toLinearMap = A := by
    ext i j
    have he := hw (Pi.single (fun _ => j) 1)
    rw [wordRepresentation_reduce,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
    simpa [Matrix.of_apply] using congrFun he (fun _ => i)
  rw [← hm,LinearMap.toMatrix'_mulVec]
  rfl

omit [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] in
theorem label_split (e n : ZMod p) (u : I → ZMod p × ZMod p)
    (c : PairIndex I → ZMod p) (x : Col I (PairIndex I) → ZMod p) :
    columnSplit I p (markFieldAct (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c x) =
      (mOneAct e 1 u (fun a => c a / n) (columnSplit I p x).1, (columnSplit I p x).2) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    apply Prod.ext <;> simp [columnSplit,mOneAct,markShift,markFieldAct] <;> ring
  · funext a
    simp [columnSplit,mOneAct,markCentral,markDet,markFieldAct,div_eq_mul_inv]
    ring

omit [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] in
theorem label_scaled (e n : ZMod p) (hn : n ≠ 0) (u : I → ZMod p × ZMod p)
    (c : PairIndex I → ZMod p) (x : Col I (PairIndex I) → ZMod p) :
    splitPureCopies I (ZMod p) (unscaleMark n
      (markFieldAct (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c x)) =
      (mOneAct e n u c (splitPureCopies I (ZMod p) (unscaleMark n x)).1,
       (columnSplit I p x).2) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    apply Prod.ext <;> simp [splitPureCopies,unscaleMark,mOneAct,markShift,markFieldAct] <;> ring
  · funext a
    simp [splitPureCopies,unscaleMark,mOneAct,markCentral,markDet,markFieldAct]
    field_simp
    <;> ring

end Q484.Height

