import Q484.Smooth.GlobalActiveLift

namespace Q484.Smooth
noncomputable section
open scoped Classical

variable {k r N J d : ℕ} (ι : Fin k ↪ Fin r)

def activeRestEquiv : activeRest ι ≃ Fin (r-k) :=
  Fintype.equivFinOfCardEq (by
    have h := Fintype.card_congr (activePick ι)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    omega)

def uniformPick : Fin k ⊕ Fin (r-k) ≃ Fin r :=
  (Equiv.sumCongr (Equiv.refl _) (activeRestEquiv ι).symm).trans (activePick ι)

theorem uniformPick_grid (w : Fin (r-k) → Fin N) (i : Fin k → Fin N) :
    registerSplit N (uniformPick ι) (w,i) =
      activeGrid ι N (w ∘ activeRestEquiv ι,i) := by
  funext j
  obtain ⟨a,rfl⟩ := (activePick ι).surjective j
  cases a <;> simp [registerSplit, uniformPick, activeGrid]

variable {β G : Type} [DecidableEq β] [NeZero N]
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ t, Function.Bijective (q t))
    (e : Fin r ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d)
    (z : Fin k × β → JetIndex d J) (w : Fin (r-k) → Fin N) (i : Fin k → Fin N)

theorem globalActiveX_uniform (t : Fin k) (a : Option (β × Fin d)) :
    (if a = some (p t) then ((i t).val : ℂ) else 0) +
      activeOptionOffset e p (w ∘ activeRestEquiv (activeEmbedding e p)) (activeJetDigits e z) t a =
    a.elim 1 (fun b => (globalActiveX q
      (globalRegister q hq e (uniformPick (activeEmbedding e p)) J ((z,w),i))
      (t,b.1) b.2 : ℂ)) := by
  have h : globalRegister q hq e (uniformPick (activeEmbedding e p)) J ((z,w),i) =
      globalRegister q hq e (activePick (activeEmbedding e p)) J
        ((z,w ∘ activeRestEquiv (activeEmbedding e p)),i) := by
    change Q484.Corners.jetBoxEquiv q hq e J
      (z,registerSplit N (uniformPick (activeEmbedding e p)) (w,i)) = _
    exact congrArg (fun y => Q484.Corners.jetBoxEquiv q hq e J (z,y)) (uniformPick_grid (activeEmbedding e p) w i)
  rw [h]
  exact globalActiveX_option q hq e p z _ i t a

end
end Q484.Smooth

