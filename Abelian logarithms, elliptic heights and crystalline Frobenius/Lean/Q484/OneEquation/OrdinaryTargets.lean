import Q484.Tensor.ProbeTargetData
import Q484.Spectral.FixedTerminalFlux
import Q484.CompareFull.ImageGrid

namespace Q484.OneEquation
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

private theorem probePairPlaced {S : Type} [Fintype S] (Q : OrdinarySystem S)
    (q : Bool → S) (hq : Function.Injective q) (I : Set S) (hI : Set.range q = I)
    (F : ∀ s, Fintype (s ∈ I → ZMod 2)) :
    Q.placed q (fun _ => ZMod 2) (fun u => wireEnd (u false) (u true)) =
      @OrdinarySystem.value S _ Q (fun s => s ∈ I → ZMod 2) F (fullDiagonal I (ZMod 2)) := by
  subst I
  refine (Q.distinctWire q hq (ZMod 2)).trans ?_
  exact mainValueCongr Q (fun s => s ∈ Set.range q → ZMod 2) _ F _ _ rfl


theorem ordinary_pair_cost {T : ImageTarget} (ord : T.ordinary) (y z : T.Y) :
    T.cost Bool (fun b => if b then z else y) (fun _ => ZMod 2)
      (fun u => wireEnd (u false) (u true)) = T.dist y z := by
  let x : Fin 2 → T.Y := ![y,z]
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have hij : i ≠ j := by decide
  obtain ⟨Q,t,_,value,placed⟩ := ord.normal (Fin 2) x
  let q : Bool → Fin 2 := fun b => if b then j else i
  have hq : Function.Injective q := by
    intro a b e
    cases a <;> cases b <;> first | rfl | exact (hij e).elim | exact (hij e.symm).elim
  have hr : Set.range q = (({i,j} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [wire_range]
    simp [q]
  have hn : (fun u : Bool → ZMod 2 => wireEnd (u false) (u true)) ≠ 0 := by
    intro e
    have h := congrFun e (fun _ => 0)
    simp [wireEnd] at h
  have h := placed Bool q (fun _ => ZMod 2) _ hn
  rw [probePairPlaced Q q hq _ hr (fun u =>
    inferInstanceAs (Fintype (u ∈ ({i,j} : Finset (Fin 2)) → ZMod 2)))] at h
  have hx : x ∘ q = fun b : Bool => if b then z else y := by
    funext b
    cases b <;> rfl
  rw [hx] at h
  exact h.trans ((value (fun u => u ∈ ({i,j} : Finset (Fin 2)) → ZMod 2) _
    (fullDiagonal_ne_zero (({i,j} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2))).symm.trans
      (ord.wire x i j hij))

def ordinaryTargets : Set ImageTarget := {T | T.ordinary ∧ T.kirszbraun}

theorem ordinary_data (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∀ T ∈ ordinaryTargets, ProbeTargetData T := by
  rintro T ⟨ord,_⟩
  refine ⟨ord.nonneg,ord.self,ord.zero,ord.collapse,ord.transport,?_,fun y z _ =>
    ordinary_pair_cost ord y z,?_⟩
  · intro R _ _ y _
    obtain ⟨Q,t,ht,_,placed⟩ := ord.normal R y
    exact ⟨Q,t,ht,placed⟩
  · obtain ⟨cost,base⟩ := seed
    obtain ⟨Q,_⟩ := base.normal Bool (fun _ => (0,0))
    exact ⟨Q⟩

#print axioms ordinary_pair_cost
#print axioms ordinary_data
end
end Q484.OneEquation
