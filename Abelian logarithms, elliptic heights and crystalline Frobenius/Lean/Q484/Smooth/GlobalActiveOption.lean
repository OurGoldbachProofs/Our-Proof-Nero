import Q484.Smooth.GlobalShiftActive

namespace Q484.Smooth
noncomputable section

variable {β : Type} {d k k₃ N : ℕ} (e : Fin k₃ ≃ Fin k × β × Fin d)
    (p : Fin k → β × Fin d)

private theorem activeOption_rest (t : Fin k) (q : β × Fin d) (hq : q ≠ p t) :
    e.symm (t,q) ∉ Set.range (activeEmbedding e p) := by
  rintro ⟨i,hi⟩
  have h : (i,p i) = (t,q) := e.symm.injective hi
  have he : i = t := congrArg Prod.fst h
  subst i
  exact hq (congrArg Prod.snd h).symm

variable [DecidableEq β] (w : activeRest (activeEmbedding e p) → Fin N) (n : Fin k₃ → ℕ)

def activeOptionOffset (t : Fin k) : Option (β × Fin d) → ℂ
  | none => 1
  | some q => (if h : q = p t then (0 : ℂ)
      else ((w ⟨e.symm (t,q), activeOption_rest e p t q h⟩).val : ℂ)) +
      (N : ℂ) * (n (e.symm (t,q)) : ℂ)

theorem activeOptionOffset_eq (x : Fin k → Fin N) (t : Fin k) (a : Option (β × Fin d)) :
    (if a = some (p t) then ((x t).val : ℂ) else 0) + activeOptionOffset e p w n t a =
      a.elim 1 (fun q => ((activeGrid (activeEmbedding e p) N (w,x) (e.symm (t,q))).val : ℂ) +
        (N : ℂ) * (n (e.symm (t,q)) : ℂ)) := by
  cases a with
  | none => simp [activeOptionOffset, Option.elim]
  | some q =>
    by_cases h : q = p t
    · subst q
      have he : activeGrid (activeEmbedding e p) N (w,x) (e.symm (t,p t)) = x t :=
        activeGrid_apply (activeEmbedding e p) w x t
      simp [activeOptionOffset, Option.elim, he]
    · have he : activeGrid (activeEmbedding e p) N (w,x) (e.symm (t,q)) =
          w ⟨e.symm (t,q), activeOption_rest e p t q h⟩ :=
        activeGrid_rest (activeEmbedding e p) w x ⟨_, activeOption_rest e p t q h⟩
      simp [activeOptionOffset, Option.elim, he, h]

end
end Q484.Smooth
