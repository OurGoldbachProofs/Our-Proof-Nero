import Mathlib

namespace Q473Plus.Exact
open Filter

theorem ultrametricSeries {M I : Type*} [SeminormedAddCommGroup M] [IsUltrametricDist M]
    {f : I → M} {x : M} (sum : HasSum f x) {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ i, ‖f i‖ ≤ r) : ‖x‖ ≤ r := by
  classical
  have closed : IsClosed {y : M | ‖y‖ ≤ r} := isClosed_le continuous_norm continuous_const
  apply closed.mem_of_tendsto sum
  apply Eventually.of_forall
  intro s
  change ‖∑ i ∈ s, f i‖ ≤ r
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (bound i) ih)

theorem closedSeriesError {M I : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] (L : AddSubgroup M) (closed : IsClosed (L : Set M))
    {f g : I → M} {x y : M} (s : HasSum f x) (t : HasSum g y)
    (err : ∀ i, f i - g i ∈ L) : x-y ∈ L := by
  apply closed.mem_of_tendsto (s.sub t)
  exact Eventually.of_forall fun u => L.sum_mem (fun i _ => err i)

theorem productError {G M : Type*} [Monoid G] [AddCommGroup M]
    (log : G → M) (L E : AddSubgroup M) (sub : E ≤ L) (unit : log 1 = 0)
    (prod : ∀ x y, log x ∈ L → log y ∈ L → log (x*y) - (log x + log y) ∈ E)
    (w : List G) (mem : ∀ x ∈ w, log x ∈ L) :
    log w.prod ∈ L ∧ log w.prod - (w.map log).sum ∈ E := by
  induction w with
  | nil => simp [unit]
  | cons x w ih =>
    obtain ⟨hw,he⟩ := ih (fun y hy => mem y (by simp [hy]))
    have hx := mem x (by simp)
    have h := prod x w.prod hx hw
    simp only [List.prod_cons,List.map_cons,List.sum_cons]
    constructor
    · simpa only [sub_add_cancel] using L.add_mem (sub h) (L.add_mem hx hw)
    · convert E.add_mem h he using 1
      abel

end Q473Plus.Exact
