import Q473Plus.Lie.Multiplicity
namespace Q473Plus.Lie.Nearby
open Matrix
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I] {d m : J → ℕ}

theorem unit_projector
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End F (I → F))
    (z : ∀ i, Fin (d i))
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, E i a b * E j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → E i a b * E i c e = 0)
    (B : ∀ i, Fin (m i) → I → F) (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I)
    (P Q : Matrix I I F) (hp : P * Q = 1)
    (col : ∀ j k a i, Q i (e ⟨j,k,a⟩) = E j a (z j) (B j k) i)
    (i : J) (a : Fin (d i)) (D : Matrix I I F) (act : ∀ x, D *ᵥ x = E i a a x) :
    P * D * Q = blockUnit e F i a a := by
  classical
  apply Matrix.ext
  intro r s
  obtain ⟨⟨j,k,b⟩,rfl⟩ := e.surjective s
  have hc : (fun t => Q t (e ⟨j,k,b⟩)) = E j b (z j) (B j k) := funext (col j k b)
  rw [Matrix.mul_assoc]
  change (P *ᵥ (D *ᵥ (fun t => Q t (e ⟨j,k,b⟩)))) r = _
  rw [act,hc]
  by_cases h : (⟨j,k,b⟩ : Σ i, Fin (m i) × Fin (d i)) ∈
      Set.range (fun l : Fin (m i) => (⟨i,l,a⟩ : Σ i, Fin (m i) × Fin (d i)))
  · obtain ⟨l,hl⟩ := h
    have hij : i = j := congrArg Sigma.fst hl
    subst j
    have he : (l,a) = (k,b) := by simpa using hl
    obtain ⟨hlk,hab⟩ := Prod.mk.inj he
    subst k
    subst b
    have ha : E i a a (E i a (z i) (B i l)) = E i a (z i) (B i l) :=
      congrArg (fun f : Module.End F (I → F) => f (B i l)) (mul i a a (z i))
    rw [ha,← hc]
    change (P * Q) r (e ⟨i,l,a⟩) = _
    rw [hp,blockUnit,Matrix.sum_apply,Finset.sum_eq_single l]
    · simp [vecMulVec,blockVector,Matrix.one_apply]
    · intro q _ hq
      have hn : e ⟨i,l,a⟩ ≠ e ⟨i,q,a⟩ := by simpa using hq.symm
      simp only [vecMulVec,of_apply,blockVector,if_neg hn,mul_zero]
    · simp
  · have hz : E i a a * E j b (z j) = 0 := by
      by_cases hij : i = j
      · subst j
        exact cross i a a b (z i) (fun hab => h ⟨k,by rw [hab]⟩)
      exact off i j hij a a b (z j)
    have ha : E i a a (E j b (z j) (B j k)) = 0 :=
      congrArg (fun f : Module.End F (I → F) => f (B j k)) hz
    rw [ha,mulVec_zero,Pi.zero_apply,blockUnit,Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hn : e ⟨j,k,b⟩ ≠ e ⟨i,l,a⟩ := fun eq => h ⟨l,(e.injective eq).symm⟩
    simp only [vecMulVec,of_apply,blockVector,if_neg hn,mul_zero]

end Q473Plus.Lie.Nearby
