import Q484.Spectral.SweepAllEdges

namespace Q484.Spectral
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)


theorem sweepEdgeFactors
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs (latticeStart c seq) i) → ZMod (P e.val.1).m)
      ((e : nodeInputs (latticeStop c seq) i) → ZMod (P e.val.1).m) ℂ)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
    (f : (a : LatticeEdge P) → ZMod (P a.1).m) (y : latticeFrontierWords c seq 0) :
    (∏ j, sweepFactors (latticeStart c seq) (latticeStop c seq)
      (fun a => ZMod (P a.1).m) V n le_rfl w
      ((latticeInternalEquiv c seq ord).symm f).2 y
      ((latticeInternalEquiv c seq ord).symm f).1 j) =
    portGate ((fun e : latticeCut c seq 0 => f e.val) = y) *
      (∏ i, legSign (w i).2 (fun e => f e.val)) *
      ∏ i, V i (fun e => f e.val) (legPerm (w i).1 (fun e => f e.val)) := by
  let u := latticeInternalEquiv c seq ord
  have read (e : LatticeEdge P) (he : latticeStart c seq e ≤ n) :
      sweepRead (latticeStart c seq) (latticeStop c seq) (fun a => ZMod (P a.1).m)
        n (u.symm f).2 (u.symm f).1 e he = f e :=
    congrFun (u.apply_symm_apply f) e
  rw [Fintype.prod_option, mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · have h := funext fun e : latticeCut c seq 0 =>
      read e.val (le_trans e.property.1 (Nat.zero_le _))
    unfold sweepFactors
    change (if (fun e : latticeCut c seq 0 =>
      sweepRead (latticeStart c seq) (latticeStop c seq) (fun a => ZMod (P a.1).m)
        n (u.symm f).2 (u.symm f).1 e.val (le_trans e.property.1 (Nat.zero_le _))) = y
      then (1 : ℂ) else 0) = _
    rw [h]
    by_cases hy : (fun e : latticeCut c seq 0 => f e.val) = y <;> simp [portGate, hy]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h := funext fun e : nodeOutputs (latticeStart c seq) i =>
      read e.val (le_trans e.property.le (Nat.succ_le_of_lt i.isLt))
    exact congrArg (fun b => legSign (w i).2 (fun e => f e.val) *
      V i b (legPerm (w i).1 (fun e => f e.val))) h

include ord in
theorem sweepEdgeProduct
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs (latticeStart c seq) i) → ZMod (P e.val.1).m)
      ((e : nodeInputs (latticeStop c seq) i) → ZMod (P e.val.1).m) ℂ)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
    (x : latticeFrontierWords c seq n) (y : latticeFrontierWords c seq 0) :
    sweepContract (sweepFactors (latticeStart c seq) (latticeStop c seq)
      (fun e => ZMod (P e.1).m) V n le_rfl) w x y =
    ∑ f : (a : LatticeEdge P) → ZMod (P a.1).m,
      portGate ((fun e : latticeCut c seq n => f e.val) = x) *
      (portGate ((fun e : latticeCut c seq 0 => f e.val) = y) *
        (∏ i, legSign (w i).2 (fun e => f e.val)) *
        ∏ i, V i (fun e => f e.val) (legPerm (w i).1 (fun e => f e.val))) := by
  rw [sweepAllEdges c seq ord V w x y]
  exact Finset.sum_congr rfl fun f _ => congrArg
    (fun z => portGate ((fun e : latticeCut c seq n => f e.val) = x) * z)
    (sweepEdgeFactors c seq ord V w f y)

end Q484.Spectral
