import Q484.Height.MarkedForms

namespace Q484.Height
open Q484.Crystal Matrix

variable {I J K : Type*} [Field K]

def markSolveU (n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (m : MarkIndex I J → K) (i : I) : K × K :=
  let y := U *ᵥ (fun b => m (.inl (i,b)))
  ((-n * y 0 - (v i).1) / (n * U.det), (-n * y 1 - (v i).2) / (n * U.det))

def markSolveC (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (m : MarkIndex I J → K) (j : J) : K :=
  (-n * m (.inr j) - z j -
    e * markDet (v (fst j)) (markSolveU n U v m (snd j))) / U.det

private theorem solveMarkEntry {n a b t y : K} (hn : n ≠ 0) (hb : b ≠ 0)
    (h : -(a + b*t) / n = y) : t = (-n*y - a) / b := by
  rw [div_eq_iff hn] at h
  rw [eq_div_iff hb]
  linear_combination -h

/-- The explicit inverse of the marked orbit map, before estimating norms. -/
theorem markNormalized_iff (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (m : MarkIndex I J → K) (u : I → K × K) (c : J → K) :
    markNormalized fst snd e n U v z u c = rawFrame U 1 m ↔
      u = markSolveU n U v m ∧ c = markSolveC fst snd e n U v z m := by
  have solve : ∀ u c, markNormalized fst snd e n U v z u c = rawFrame U 1 m →
      u = markSolveU n U v m ∧ c = markSolveC fst snd e n U v z m := by
    intro u' c' h
    have hu : u' = markSolveU n U v m := by
      funext i
      apply Prod.ext
      · apply solveMarkEntry hn (mul_ne_zero hn hU)
        simpa [markNormalized, rawFrame, markShift] using congrFun h (.log i 0)
      · apply solveMarkEntry hn (mul_ne_zero hn hU)
        simpa [markNormalized, rawFrame, markShift] using congrFun h (.log i 1)
    refine ⟨hu,?_⟩
    funext j
    have hj := congrFun h (.center j)
    simp only [markNormalized, rawFrame, markCentral, hu, div_eq_iff hn] at hj
    rw [markSolveC, eq_div_iff hU]
    linear_combination -hj
  refine ⟨solve u c, ?_⟩
  rintro ⟨hu,hc⟩
  obtain ⟨u',c',h⟩ := markOrbit_frame fst snd e n U v z hn hU m
  obtain ⟨hu',hc'⟩ := solve u' c' h
  rw [hu, hc, ← hu', ← hc']
  exact h

theorem markOrbit_unique (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (m : MarkIndex I J → K) :
    ∃! p : (I → K × K) × (J → K),
      markNormalized fst snd e n U v z p.1 p.2 = rawFrame U 1 m := by
  refine ⟨(markSolveU n U v m, markSolveC fst snd e n U v z m),
    (markNormalized_iff fst snd e n U v z hn hU m _ _).mpr ⟨rfl,rfl⟩, ?_⟩
  intro p hp
  obtain ⟨hu,hc⟩ := (markNormalized_iff fst snd e n U v z hn hU m _ _).mp hp
  exact Prod.ext hu hc

end Q484.Height
