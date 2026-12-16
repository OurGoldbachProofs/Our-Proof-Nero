import Q484.Readout.SeriesInflate
import Q484.Readout.AlgebraicJet

namespace Q484.PositiveSection
open Q484.Readout
variable {n l m : ℕ} {F R S : Type} [Field F]
set_option maxHeartbeats 1500000

theorem zeroOtherIndex (e : Fin n ↪ Fin l) (w : Fin m → Fin n) :
    wordIndex ⟨m,e ∘ w⟩ = inflateIndex e (wordIndex ⟨m,w⟩) := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨a,rfl⟩ := h
    simp only [inflateIndex,e.injective.extend_apply,wordIndex,Function.comp_apply,
      e.injective.eq_iff]
  · have hn (a : Fin m) : e (w a) ≠ i := fun he => h ⟨_,he⟩
    simp [inflateIndex,Function.extend_apply' _ _ _ h,wordIndex,hn]

theorem zeroOtherInflate [Zero S] (e : Fin n ↪ Fin l) (D : Fin n → R → R)
    (T : Fin l → S → S) (φ : R → S) (ev : S → F) (x : R)
    (hz : ev 0 = 0) (ht : ∀ i, T i 0 = 0)
    (hon : ∀ i p, T (e i) (φ p) = φ (D i p))
    (hoff : ∀ i ∉ Set.range e, ∀ p, T i (φ p) = 0) :
    algebraicJet T ev (φ x) = inflateJet e (algebraicJet D (ev ∘ φ) x) := by
  classical
  have hzero {b : ℕ} (w : Fin b → Fin l) : wordDeriv T w 0 = 0 := by
    induction b with
    | zero => rfl
    | succ b ih => rw [wordDeriv,ht,ih]
  have hword {b : ℕ} (w : Fin b → Fin n) (p : R) :
      wordDeriv T (e ∘ w) (φ p) = φ (wordDeriv D w p) := by
    induction b generalizing p with
    | zero => rfl
    | succ b ih =>
      rw [wordDeriv,wordDeriv,Function.comp_apply,hon]
      exact ih (Fin.tail w) _
  have hout {b : ℕ} (w : Fin b → Fin l) (p : R)
      (h : ¬ ∃ u : Fin b → Fin n, e ∘ u = w) : wordDeriv T w (φ p) = 0 := by
    induction b generalizing p with
    | zero => exact (h ⟨Fin.elim0,funext fun i => Fin.elim0 i⟩).elim
    | succ b ih =>
      rw [wordDeriv]
      by_cases hh : w 0 ∈ Set.range e
      · obtain ⟨a,ha⟩ := hh
        rw [← ha,hon]
        apply ih
        rintro ⟨u,hu⟩
        apply h
        refine ⟨Fin.cons a u,?_⟩
        funext i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ i => simpa [Fin.tail] using congrFun hu i
      · rw [hoff _ hh,hzero]
  funext k
  let emb (b : ℕ) : (Fin b → Fin n) ↪ (Fin b → Fin l) :=
    ⟨fun u => e ∘ u,fun _ _ h => funext fun i => e.injective (congrFun h i)⟩
  have hemb (b : ℕ) (u : Fin b → Fin n) : emb b u = e ∘ u := rfl
  unfold algebraicJet wordCoefficient
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (emb (∑ i, k i)))) (by
    intro w _ hw
    have hh : ¬ ∃ u, e ∘ u = w := by simpa [hemb] using hw
    simp [hout w x hh,hz]), Finset.sum_map]
  by_cases hk : k ∈ Set.range (inflateIndex e)
  · obtain ⟨a,rfl⟩ := hk
    rw [inflateIndex_sum]
    simp only [inflateJet,(inflateIndex_injective e).extend_apply,
      hemb,zeroOtherIndex,(inflateIndex_injective e).eq_iff,
      hword,Function.comp_apply]
  · have hn (a : Fin n → ℕ) : inflateIndex e a ≠ k := fun h => hk ⟨a,h⟩
    simp [inflateJet,Function.extend_apply' _ _ _ hk,hemb,zeroOtherIndex,hn]

end Q484.PositiveSection
