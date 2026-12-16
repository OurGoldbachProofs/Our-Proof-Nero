import Q484.Spectral.ImageTarget
import Q484.Spectral.DistinctWire
import Q484.Spectral.PlacedMain

namespace Q484.Tensor
open Q484.Spectral Real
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

theorem probeOneDistance (T : ImageTarget)
    (normal : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y),
      ∃ (Q : OrdinarySystem S) (t : ℝ), 0 ≤ t ∧
        (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          T.cost S x D V = t * (log (Q.value D V) / log 2)) ∧
        ∀ (I : Type) [Fintype I] (e : I → S) (D : I → Type)
          [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          T.cost I (x ∘ e) D V = t * (log (Q.placed e D V) / log 2))
    (collapse : ∀ (S : Type) [Fintype S] (y : T.Y)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → T.cost S (fun _ => y) D V = 0)
    (self : ∀ y, T.dist y y = 0)
    (wire₂ : ∀ y z : T.Y, y ≠ z →
      T.cost Bool (fun b => if b then z else y) (fun _ => ZMod 2)
        (fun u => wireEnd (u false) (u true)) = T.dist y z)
    {r : ℕ} (x : Fin r → T.Y) (i j : Fin r) (hij : i ≠ j) :
    T.cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
      (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) = T.dist (x i) (x j) := by
  let inst : Nontrivial (Fin r) := ⟨⟨i,j,hij⟩⟩
  obtain ⟨Q,t,_,value,placed⟩ := normal (Fin r) x
  let q : Bool → Fin r := fun b => if b then j else i
  have hq : Function.Injective q := by
    intro a b e
    cases a <;> cases b <;> first | rfl | exact (hij e).elim | exact (hij e.symm).elim
  have hr : Set.range q = (({i,j} : Finset (Fin r)) : Set (Fin r)) := by
    rw [wire_range]
    simp [q]
  have hn : (fun u : Bool → ZMod 2 => wireEnd (u false) (u true)) ≠ 0 := by
    intro e
    have h := congrFun e (fun _ => 0)
    simp [wireEnd] at h
  refine (value (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2) _
    (fullDiagonal_ne_zero (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2))).trans ?_
  have h := placed Bool q (fun _ => ZMod 2) _ hn
  rw [probePairPlaced Q q hq _ hr (fun u =>
    inferInstanceAs (Fintype (u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)))] at h
  refine h.symm.trans ?_
  have hx : x ∘ q = fun b : Bool => if b then x j else x i := by
    funext b
    cases b <;> rfl
  rw [hx]
  by_cases he : x i = x j
  · rw [he, self]
    simpa only [ite_self] using collapse Bool (x j) (fun _ => ZMod 2) _ hn
  · exact wire₂ (x i) (x j) he

end
end Q484.Tensor
