import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open Filter

theorem accumulator_sum {G : Type*} [AddCommGroup G] {n : ℕ} (a : Fin n → G)
    (z : Fin (n+1) → G) (h : ∀ i : Fin n, z i.castSucc + a i = z i.succ) :
    z 0 + ∑ i, a i = z (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← add_assoc]
    have h0 : z 0 + a 0 = z (0 : Fin (n+1)).succ := h 0
    rw [h0]
    exact ih (fun i => a i.succ) (fun i => z i.succ)
      (fun i => by simpa only [Fin.succ_castSucc] using h i.succ)

theorem affine_accumulator {k : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    [DecidableEq k] (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    {n : ℕ} (a : Fin n → E.Point) :
    ∃ z : Fin (n+1) → E.Point, (∀ i, z i ∈ affineOpen E) ∧
      (∀ i : Fin n, z i.castSucc + a i = z i.succ) ∧
      ∀ i : Fin n, affineCoords E (z i.castSucc) false ≠ affineCoords E (a i) false := by
  let : Infinite E.Point := infinite_affine_points E
  let b (j : ℕ) := if hj : j < n then a ⟨j,hj⟩ else 0
  let t (i : Fin (n+1)) := ∑ j ∈ Finset.range i.val, b j
  have shift (c : E.Point) (p : E.Point → Prop) (hp : ∀ᶠ x in cofinite, p x) :
      ∀ᶠ x in cofinite, p (x + c) := by
    change Set.Finite {x : E.Point | ¬ p (x + c)}
    have hf : Set.Finite {x : E.Point | ¬ p x} := hp
    exact hf.preimage ((show Function.Injective (fun x : E.Point => x + c) from
      fun _ _ h => add_right_cancel h).injOn)
  have hu : ∀ᶠ x in cofinite, ∀ i, x + t i ∈ affineOpen E := by
    apply eventually_all.mpr
    intro i
    exact shift (t i) (fun x => x ∈ affineOpen E) (affineOpen_finite E)
  have hv : ∀ᶠ x in cofinite, ∀ i : Fin n,
      affineCoords E (x + t i.castSucc) false ≠ affineCoords E (a i) false := by
    apply eventually_all.mpr
    intro i
    apply shift (t i.castSucc) (fun y => affineCoords E y false ≠ affineCoords E (a i) false)
    exact (avoid_vertical_abscissa E (affineCoords E (a i) false)).mono (fun _ h => h.2)
  obtain ⟨x,hx,hy⟩ := (hu.and hv).exists
  refine ⟨fun i => x + t i,hx,?_,hy⟩
  intro i
  change x + (∑ j ∈ Finset.range i.val, b j) + a i =
    x + ∑ j ∈ Finset.range (i.val+1), b j
  rw [Finset.sum_range_succ, add_assoc]
  simp [b, i.isLt]

end Q484.Crystal

