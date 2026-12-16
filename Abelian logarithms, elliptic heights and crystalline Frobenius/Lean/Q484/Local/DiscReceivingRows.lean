import Q484.Local.TranslationFiber
import Q484.Main.ReceivingKeep
import Q484.General.MarkAutomorphism

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Finset
noncomputable section

variable {n N : ℕ} [NeZero N]

def discShear (b : Fin n → ZMod N) : Equiv.Perm (FullGrid (Fin n) N) where
  toFun x := (x.1, x.2.1 + x.1.val • b, x.2.2)
  invFun y := (y.1, y.2.1 - y.1.val • b, y.2.2)
  left_inv x := by simp
  right_inv y := by simp

theorem discShear_eq (b : Fin n → ZMod N) :
    discShear b = (Q484.General.markAddEquiv b).toEquiv := by
  ext x : 1
  exact (Q484.General.markAddEquiv_apply b x).symm

private theorem discFiltered {I : Type} (p : I → Prop) (d : DecidablePred p)
    (s : Finset I) (i : I) (hi : i ∈ @Finset.filter I p d s) : p i := by
  letI := d
  exact (mem_filter.mp hi).2

theorem discShear_translate (b : Fin n → ZMod N) (x : FullGrid (Fin n) N)
    (a : Option (Fin n) → Fin n → ZMod N) :
    (discShear b).symm (x + gridTorsionEmbed (Fin n) N a) =
      (discShear b).symm x + gridTorsionEmbed (Fin n) N a := by
  change (x.1 + 0, x.2.1 + a none - (x.1 + 0).val • b, _) =
    (x.1 + 0, x.2.1 - x.1.val • b + a none, _)
  rw [add_zero, add_sub_right_comm]
  rfl

variable {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} (E : VectorExtension V)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (H : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}

theorem discReceivingRows (rows : receivingRows E ep v C.U C.coord H k m D Q label) :
    ∃ c : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] (σ : D r →ₐ[K] L),
    let N := m r ^ k
    ∃ (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop),
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ y,
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ x, receivingPoints E σ (gridBlock (Q r) (label r) x none) =
        receivingPoints E σ (gridBlock 0 (label r) (discShear b x) none) +
          ep (((x.1.val : L) / N) • v)) ∧
      (∀ y, accept y → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E σ (gridBlock 0 (label r) y j))) ∧
      ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E σ (gridBlock (Q r) (label r) x j)) := by
  obtain ⟨c,hr⟩ := rows
  refine ⟨c,?_⟩
  filter_upwards [hr] with r h
  intro _ σ N
  obtain ⟨b,_,split,slices⟩ := h σ
  choose bad bound ok using fun j : Fin N => slices j.val
  let keep := fun x : FullGrid (Fin n) N => ∀ j, gridLabel x j ∉ bad x.1
  refine ⟨b,fun y => keep ((discShear b).symm y),?_,?_,?_,?_⟩
  · intro q hq y
    refine le_trans ?_ (translationFiber bad (2*c) q bound hq ((discShear b).symm y))
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hh := @discFiltered _ _ _ _ a ha
    change ¬ keep ((discShear b).symm (y + gridTorsionEmbed (Fin n) N a)) at hh
    rw [discShear_translate] at hh
    exact hh
  · intro x
    change receivingPoints E σ (x.1.val • Q r + label r x.2.1) =
      receivingPoints E σ (x.1.val • (0 : fieldRows E.total (D r)) +
        label r (x.2.1 + x.1.val • b)) + _
    rw [smul_zero, zero_add]
    exact split x.1.val x.2.1
  · intro y
    obtain ⟨x,rfl⟩ := (discShear b).surjective y
    intro hkeep j
    change keep ((discShear b).symm (discShear b x)) at hkeep
    rw [Equiv.symm_apply_apply] at hkeep
    cases j with
    | none =>
      change rowBound _ _ _ _ (receivingPoints E σ (x.1.val • (0 : fieldRows E.total (D r)) +
        label r (x.2.1 + x.1.val • b)))
      rw [smul_zero, zero_add]
      exact (ok x.1 x.2.1 (hkeep none)).2.1
    | some i => exact (ok x.1 (x.2.2 i) (hkeep (some i))).1
  intro x
  intro hkeep j
  change keep ((discShear b).symm (discShear b x)) at hkeep
  rw [Equiv.symm_apply_apply] at hkeep
  cases j with
  | none => exact (ok x.1 x.2.1 (hkeep none)).2.2
  | some i => exact (ok x.1 (x.2.2 i) (hkeep (some i))).1

end
end Q484.Local
