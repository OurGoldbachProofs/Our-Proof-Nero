import GapsFixedMirror

namespace Gaps.Fixed

theorem orient_window {k K : ℕ} {rev : Bool} {U H : Fin K → ℕ}
    (mir : Mirror rev U H) {S : Finset (Fin K)} {f : Fin (k+1) → Fin K}
    (inc : StrictMono f) (mem : ∀ i, f i ∈ fromSet rev S)
    (step : ∀ i : Fin k, ∀ x ∈ fromSet rev S, f i.castSucc < x → x < f i.succ → False) :
    ∃ I : Fin (k+1) → Fin K, StrictMono I ∧ (∀ i, I i ∈ S) ∧
      (∀ i : Fin k, ∀ x ∈ S, I i.castSucc < x → x < I i.succ → False) ∧
      ∀ j : Fin k, (fun i : Fin k => H (I i.succ) - H (I i.castSucc)) (orient rev j) =
        U (f j.succ) - U (f j.castSucc) := by
  cases rev
  · refine ⟨f,inc,?_,?_,?_⟩
    · intro i
      simpa [fromSet,orient] using mem i
    · intro i x hx
      exact step i x (by simpa [fromSet,orient] using hx)
    · intro j
      simpa [orient] using (mir _ _ (inc (Fin.castSucc_lt_succ (i := j)))).symm
  · refine ⟨fun i => (f i.rev).rev,?_,?_,?_,?_⟩
    · intro i j hij
      exact Fin.rev_lt_rev.mpr (inc (Fin.rev_lt_rev.mpr hij))
    · intro i
      simpa [fromSet,orient] using mem i.rev
    · intro i x hx hleft hright
      refine step i.rev x.rev (by simpa [fromSet,orient] using hx) ?_ ?_
      · simpa [Fin.rev_succ] using Fin.rev_lt_rev.mpr hright
      · simpa [Fin.rev_castSucc] using Fin.rev_lt_rev.mpr hleft
    · intro j
      simpa [orient,Fin.rev_succ,Fin.rev_castSucc] using
        (mir _ _ (inc (Fin.castSucc_lt_succ (i := j)))).symm

#print axioms orient_window
end Gaps.Fixed
