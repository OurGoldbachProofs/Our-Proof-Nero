import Q484.Curve.Commute
import Q484.Curve.Integration

namespace Q484.Curve

variable {A : Type*} [AddCommGroup A]

/-- The kernel on geometric points after the five embeddings have been ordered. -/
def geometricTrace (A : Type*) [AddCommGroup A] : AddSubgroup (Fin 5 → A) where
  carrier := {x | ∑ j, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ j, x j = 0 at hx
    change ∑ j, y j = 0 at hy
    change ∑ j, (x + y) j = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change ∑ j, x j = 0 at hx
    change ∑ j, (-x) j = 0
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hx, neg_zero]

private def completeTrace (x : Fin 4 → A) : geometricTrace A :=
  ⟨Fin.cases (motive := fun _ => A) (-(∑ j, x j)) x, by
    change (∑ j : Fin 5, Fin.cases (motive := fun _ => A) (-(∑ k, x k)) x j) = 0
    rw [Fin.sum_univ_succ]
    simp⟩

/-- Forget the first point, which is forced by the other four. -/
def geometricTraceEquiv : geometricTrace A ≃+ (Fin 4 → A) where
  toFun x j := x.val j.succ
  invFun := completeTrace
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · have hx : ∑ k, x.val k = 0 := x.property
      rw [Fin.sum_univ_succ] at hx
      exact (eq_neg_of_add_eq_zero_left hx).symm
    · rfl
  right_inv x := by funext j; rfl
  map_add' _ _ := rfl

/-- Entrywise action combined with reindexing. The permutation accounts for
the action of a Galois element on the embeddings of the quintic field. -/
def traceAction (f : A →+ A) (p : Equiv.Perm (Fin 5)) :
    geometricTrace A →+ geometricTrace A where
  toFun x := ⟨fun j => f (x.val (p j)), by
    change (∑ j, f (x.val (p j))) = 0
    have hx : ∑ j, x.val j = 0 := x.property
    rw [← map_sum, Equiv.sum_comp p x.val, hx, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext j
    exact map_zero f
  map_add' x y := by
    apply Subtype.ext
    funext j
    exact map_add f (x.val (p j)) (y.val (p j))

theorem trace_CM_square (I : A →+ A) (sq : ∀ x, I (I x) = -x)
    (x : geometricTrace A) : traceAction I 1 (traceAction I 1 x) = -x := by
  apply Subtype.ext
  funext j
  exact sq (x.val j)

theorem trace_CM_reverse (I c : A →+ A) (p : Equiv.Perm (Fin 5))
    (rev : ∀ x, c (I x) = -I (c x)) (x : geometricTrace A) :
    traceAction c p (traceAction I 1 x) = -traceAction I 1 (traceAction c p x) := by
  apply Subtype.ext
  funext j
  exact rev (x.val (p j))

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The coordinate logarithm in the four free geometric factors. -/
def traceLog (L : A →+ V) : geometricTrace A →+ (Fin 4 → V) where
  toFun x j := L (x.val j.succ)
  map_zero' := by funext j; exact map_zero L
  map_add' x y := by funext j; exact map_add L (x.val j.succ) (y.val j.succ)

/-- §12, CM obstruction on the actual sum kernel. The elliptic curve supplies
the two endomorphism identities and the differential of CM on its logarithm.
Rational points are fixed under the combined conjugation and permutation. -/
theorem geometricTrace_strict (Γ : AddSubgroup (geometricTrace A))
    (I c : A →+ A) (p : Equiv.Perm (Fin 5))
    (sq : ∀ x, I (I x) = -x) (rev : ∀ x, c (I x) = -I (c x))
    (fixed : ∀ x ∈ Γ, ∀ j, c (x.val (p j)) = x.val j)
    (T : geometricTrace A) (hT : T ∈ Γ) (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0)
    (L : A →+ V) (i : K) (scalar : ∀ x, L (I x) = i • L x) :
    divisionSet Γ ⊂ logPreimage Γ (traceLog L) K := by
  have hf : ∀ x ∈ Γ, traceAction c p x = x := by
    intro x hx
    exact Subtype.ext (funext (fixed x hx))
  have hr := trace_CM_reverse I c p rev T
  rw [hf T hT] at hr
  apply cm_strict Γ (traceAction I 1) (traceAction c p) T hT hf hr
    (trace_CM_square I sq T) infinite (traceLog L) i
  funext j
  exact scalar (T.val j.succ)

end Q484.Curve
