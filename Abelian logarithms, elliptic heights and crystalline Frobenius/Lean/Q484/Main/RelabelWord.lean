import Q484.MovingCompare.WordSize
open scoped NumberField
namespace Q484.Main
open Q484.MovingCompare

/-- Pull back a common denominator and all conjugate bounds along any
map of alphabets. Only the list of letters in a word has to be finite. -/
theorem relabel_word {K X Ξ F : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l : ℕ} {x W B : ℝ} (raw : F → Matrix X X K) (U : Matrix X X K)
    (f : Ξ → F) (digits : Fin (n*l) × Bool → ℤ → List (Option Ξ))
    (v : WordSize (n := n) (l := l) x (fun i => Option.elim i 1 raw * U)
        (fun a j => (digits a j).map (Option.map f)) W B) :
    Nonempty (WordSize (n := n) (l := l) x (fun i => Option.elim i 1 (raw ∘ f) * U)
      digits W B) := by
  refine ⟨⟨v.J,v.hJ,v.length,v.size,v.hsize,?_,?_,?_,v.hB,v.hJlog⟩⟩
  · intro a j hj
    simpa only [List.length_map] using v.hlen a j hj
  · intro a j hj z hz
    have h := v.hden a j hj _ (List.mem_map_of_mem (f := Option.map f) hz)
    cases z <;> exact h
  · intro a j hj z hz
    have h := v.hall a j hj _ (List.mem_map_of_mem (f := Option.map f) hz)
    cases z <;> exact h

theorem finite_frequencies {Ξ : Type} {l m : ℕ}
    (freq : Ξ → Fin l → ℤ) (h : ∀ w i, ‖(freq w i : ℂ)‖ ≤ (m:ℝ)) :
    ∃ (F : Type) (_ : Fintype F) (g : F → Fin l → ℤ) (f : Ξ → F),
      (∀ w i, ‖(g w i : ℂ)‖ ≤ (m:ℝ)) ∧ ∀ w, g (f w) = freq w := by
  classical
  let F := Fin l → Set.Icc (-(m:ℤ)) (m:ℤ)
  have hb (w : Ξ) (i : Fin l) : freq w i ∈ Set.Icc (-(m:ℤ)) (m:ℤ) := by
    have hi := h w i
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hi
    exact abs_le.mp (by exact_mod_cast hi : |freq w i| ≤ (m:ℤ))
  refine ⟨F,inferInstance,(fun w i => (w i).val),(fun w i => ⟨_,hb w i⟩),?_,fun _ => rfl⟩
  intro w i
  change ‖((w i).val : ℂ)‖ ≤ (m:ℝ)
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast (abs_le.mpr (w i).property : |(w i).val| ≤ (m:ℤ))

end Q484.Main
