import Mathlib
namespace Q473Plus.Lie.Nearby
open Matrix
variable {F I J T : Type} [Field F] [Fintype I] {s : J → ℕ}

theorem unit_expansion
    (E : ∀ i, Fin (s i) → Fin (s i) → Module.End F (I → F))
    (z : ∀ i, Fin (s i))
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, E i a b * E j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → E i a b * E i c e = 0)
    (D : ∀ i, Fin (s i) → Fin (s i) → Matrix I I F)
    (proj : ∀ i a b w, D i a b *ᵥ w = E i a b w)
    (X : T → Matrix I I F)
    (mem : ∀ t, X t ∈ Submodule.span F (Set.range
      (fun q : Σ i, Fin (s i) × Fin (s i) => D q.1 q.2.1 q.2.2))) :
    ∃ C : ∀ i, T → Matrix (Fin (s i)) (Fin (s i)) F, ∀ i b t v,
      X t *ᵥ (E i b (z i) v) = ∑ k, C i t k b • E i k (z i) v := by
  have col (i : J) (b : Fin (s i)) (t : T) : ∃ c : Fin (s i) → F,
      ∀ v, X t *ᵥ (E i b (z i) v) = ∑ k, c k • E i k (z i) v := by
    have h := mem t
    generalize X t = Y at h ⊢
    induction h using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨⟨j,a,l⟩,rfl⟩ := hA
      by_cases hji : j = i
      · subst j
        by_cases hl : l = b
        · subst l
          refine ⟨fun k => if k = a then 1 else 0,fun v => ?_⟩
          change D i a b *ᵥ (E i b (z i) v) = _
          rw [proj]
          have he : E i a b (E i b (z i) v) = E i a (z i) v :=
            congrArg (fun f : Module.End F (I → F) => f v) (mul i a b (z i))
          simp [he,ite_smul]
        · refine ⟨0,fun v => ?_⟩
          change D i a l *ᵥ (E i b (z i) v) = _
          rw [proj]
          have he : E i a l (E i b (z i) v) = 0 :=
            congrArg (fun f : Module.End F (I → F) => f v) (cross i a l b (z i) hl)
          simp [he]
      · refine ⟨0,fun v => ?_⟩
        change D j a l *ᵥ (E i b (z i) v) = _
        rw [proj]
        have he : E j a l (E i b (z i) v) = 0 :=
          congrArg (fun f : Module.End F (I → F) => f v) (off j i hji a l b (z i))
        simp [he]
    | zero => exact ⟨0,fun v => by simp⟩
    | add A B _ _ ha hb =>
      obtain ⟨c,hc⟩ := ha
      obtain ⟨d,hd⟩ := hb
      refine ⟨c+d,fun v => ?_⟩
      simp only [add_mulVec,hc,hd,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    | smul r A _ ha =>
      obtain ⟨c,hc⟩ := ha
      refine ⟨r • c,fun v => ?_⟩
      simp only [smul_mulVec,hc,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  choose c hc using col
  exact ⟨fun i t => Matrix.of (fun k b => c i b t k),hc⟩

end Q473Plus.Lie.Nearby
