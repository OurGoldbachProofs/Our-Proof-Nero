import Q473Plus.Cad.Polydisc

open Set

namespace Q473Plus.Cad

variable {k : Type*} [NontriviallyNormedField k] [MeasurableSpace k]

theorem split_cons {n : ℕ} (x : k) (y : Fin n → k) :
    (splitDisc n).symm (x,y) = Fin.cons x y := by
  change Fin.insertNth (α := fun _ => k) 0 x y = _
  exact Fin.insertNth_zero' x y

theorem coordinate_slices (B : Set k) (n : ℕ) (f : (Fin n → k) → k)
    (h : ∀ a : Fin n → k, (∀ i, a i ∈ B) → ∀ i : Fin n, ∀ x ∈ B,
      ∃ (p : FormalMultilinearSeries k k k) (r : ENNReal),
        HasFPowerSeriesOnBall (fun t => f (a + Pi.single i (t-x))) p x r ∧
          B ⊆ Metric.eball x r) :
    discSlices B n f := by
  have box (m : ℕ) (a : Fin m → k) (ha : a ∈ polyBox B m) : ∀ i, a i ∈ B := by
    induction m with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      have hh : (splitDisc m a).1 ∈ B ∧ (splitDisc m a).2 ∈ polyBox B m := ha
      have he := split_cons (splitDisc m a).1 (splitDisc m a).2
      rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at he
      intro i
      rw [he]
      cases i using Fin.cases with
      | zero => simpa using hh.1
      | succ i => simpa using ih _ hh.2 i
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro y hy x hx
      have ha : ∀ i, (Fin.cons x y : Fin (n+1) → k) i ∈ B := by
        intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using box n y hy i
      have he (t : k) : (splitDisc n).symm (t,y) =
          (Fin.cons x y : Fin (n+1) → k) + Pi.single 0 (t-x) := by
        rw [split_cons]
        ext i
        cases i using Fin.cases <;> simp [Pi.single_apply]
      simp_rw [he]
      exact h _ ha 0 x hx
    · intro x hx
      apply ih
      intro a ha i u hu
      have hb : ∀ j, (Fin.cons x a : Fin (n+1) → k) j ∈ B := by
        intro j
        cases j using Fin.cases with
        | zero => simpa using hx
        | succ j => simpa using ha j
      have he (t : k) : (splitDisc n).symm (x, a + Pi.single i (t-u)) =
          (Fin.cons x a : Fin (n+1) → k) + Pi.single i.succ (t-u) := by
        rw [split_cons]
        ext j
        cases j using Fin.cases <;> simp [Pi.single_apply]
      simp_rw [he]
      exact h _ hb i.succ u hu

end Q473Plus.Cad
