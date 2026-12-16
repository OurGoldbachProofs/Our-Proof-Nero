import Q484.Local.ArchFraction

namespace Q484.PositiveSection
open Q484.Division Q484.Readout Finset
open scoped Classical Fin.CommRing

theorem letterGoodArchSingle {n N q : ℕ} [NeZero N] {W : Type}
    (height : W → FullGrid (Fin n) N → ℝ) (B : ℝ)
    (arch : W → (Fin 1 → FullGrid (Fin n) N) → Prop)
    (hw : ∀ l x, (univ.filter fun a : Fin 1 × Option (Fin n) → Fin n → ZMod N =>
      ¬ arch l (x + orderedTorsionEmbed (Fin n) N 1 a)).card * q ≤
        Fintype.card (Fin 1 × Option (Fin n) → Fin n → ZMod N))
    (hh : ∀ l x, arch l x → ∀ i, height l (x i) ≤ B) :
    ∃ good : W → FullGrid (Fin n) N → Prop,
      (∀ l x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ good l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      ∀ l x, good l x → height l x ≤ B := by
  let e : (Option (Fin n) → Fin n → ZMod N) ≃
      (Fin 1 × Option (Fin n) → Fin n → ZMod N) :=
    { toFun := fun a j => a j.2
      invFun := fun a t => a (0,t)
      left_inv := fun _ => rfl
      right_inv := by
        intro a
        funext j
        rcases j with ⟨i,t⟩
        change a (0,t) = a (i,t)
        rw [Subsingleton.elim (0 : Fin 1) i] }
  refine ⟨fun l x => arch l (fun _ => x), ?_, fun l x hx => hh l (fun _ => x) hx 0⟩
  intro l x
  rw [Fintype.card_congr e]
  refine le_trans (Nat.mul_le_mul_right q ?_) (hw l (fun _ => x))
  refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩

end Q484.PositiveSection
