import Q484.Compression.LayerCount
import Q484.Smooth.MultiJet

namespace Q484.Smooth
open Finset
noncomputable section

private def prependJet {d : ℕ} (a : ℕ) : (Fin d → ℕ) ↪ (Fin (d+1) → ℕ) where
  toFun f := Fin.cons a f
  inj' := by
    intro f g h
    funext i
    simpa using congrFun h i.succ

def jetIndices : (d J : ℕ) → Finset (Fin d → ℕ)
  | 0, J => if J = 0 then ∅ else {fun _ => 0}
  | d+1, J => (range J).biUnion fun a =>
      (jetIndices d (J-a)).map (prependJet a)

theorem mem_jetIndices (d J : ℕ) (f : Fin d → ℕ) :
    f ∈ jetIndices d J ↔ ∑ i, f i < J := by
  induction d generalizing J with
  | zero =>
    have hf : f = fun _ => 0 := Subsingleton.elim _ _
    by_cases h : J = 0
    · simp [jetIndices, h]
    · simp [jetIndices, h, hf, Nat.pos_of_ne_zero h]
  | succ d ih =>
    rw [jetIndices, mem_biUnion, Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, hm⟩
      obtain ⟨g, hg, rfl⟩ := mem_map.mp hm
      rw [ih] at hg
      change (Fin.cons a g : Fin (d+1) → ℕ) 0 +
        (∑ i : Fin d, (Fin.cons a g : Fin (d+1) → ℕ) i.succ) < J
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro h
      refine ⟨f 0, mem_range.mpr (by omega), mem_map.mpr
        ⟨fun i => f i.succ, (ih _ _).mpr (by omega), ?_⟩⟩
      change (Fin.cons (f 0) (fun i : Fin d => f i.succ) : Fin (d+1) → ℕ) = f
      funext i
      cases i using Fin.cases <;> simp

theorem jetIndices_card_eq (d J : ℕ) :
    (jetIndices d J).card = Fintype.card (JetIndex d J) := by
  let e : ↥(jetIndices d J) ≃ JetIndex d J :=
    { toFun := fun a => ⟨a.val, (mem_jetIndices d J a.val).mp a.property⟩
      invFun := fun a => ⟨a.val, (mem_jetIndices d J a.val).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private theorem jetIndices_step (d J : ℕ) :
    (jetIndices (d+1) J).card =
      ∑ a ∈ range J, (jetIndices d (J-a)).card := by
  rw [jetIndices, card_biUnion]
  · simp only [card_map]
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro f hi hj
    obtain ⟨g, _, rfl⟩ := mem_map.mp hi
    obtain ⟨g', _, he⟩ := mem_map.mp hj
    change (Fin.cons j g' : Fin (d+1) → ℕ) = Fin.cons i g at he
    exact hij (by simpa using (congrFun he 0).symm)

theorem jetIndices_card (d J : ℕ) (hd : 0 < d) :
    (jetIndices d J).card = (J+d-1).choose d := by
  induction d generalizing J with
  | zero => omega
  | succ d ih =>
    rw [jetIndices_step, show J+d.succ-1 = J+d by omega]
    induction J with
    | zero => simp
    | succ J hj =>
      rw [sum_range_succ', show J.succ+d = (J+d)+1 by omega, Nat.choose_succ_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hj]
      cases d with
      | zero => simp [jetIndices, add_comm]
      | succ d =>
        rw [ih _ (by omega), show J.succ+d.succ-1 = J+d.succ by omega]
        exact Nat.add_comm _ _

/-- Line 508. Total degrees in [J-T,J), including T ≥ J. -/
theorem jet_terminal_ratio (d J T : ℕ) (hd : 0 < d) :
    J * (jetIndices d J \ jetIndices d (J-T)).card ≤
      d * T * (jetIndices d J).card := by
  have hs : jetIndices d (J-T) ⊆ jetIndices d J := by
    intro f hf
    rw [mem_jetIndices] at hf ⊢
    omega
  rw [card_sdiff_of_subset hs, jetIndices_card _ _ hd, jetIndices_card _ _ hd]
  exact Q484.Compression.terminal_layer_ratio J d T hd

end
end Q484.Smooth
