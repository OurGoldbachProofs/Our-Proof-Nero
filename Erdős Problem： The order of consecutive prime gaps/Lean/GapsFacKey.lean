import GapsBase
import GapsFacUniform
import GapsFacCount

open Finset
open scoped Classical
namespace Gaps.Fac

variable {α : Type*} {k : ℕ}

theorem index_before (e f : Fin k ≃ α) (i : Fin k) (h : e i ≠ f i)
    (agree : ∀ j, j < i → e j = f j) : i < e.symm (f i) := by
  rcases lt_trichotomy i (e.symm (f i)) with lt|eq|gt
  · exact lt
  · exact (h (e.eq_symm_apply.mp eq)).elim
  · have he := agree _ gt
    rw [Equiv.apply_symm_apply] at he
    exact (ne_of_lt gt (f.injective he.symm)).elim

/-- A level word and the relative order of each of its letters specify a listing. -/
theorem listing_unique (e f : Fin k ≃ α) (level : α → ℕ) (rank : α → Fin k)
    (same : ∀ i, level (e i) = level (f i))
    (he : ∀ i j, i < j → level (e i) = level (e j) → rank (e i) < rank (e j))
    (hf : ∀ i j, i < j → level (f i) = level (f j) → rank (f i) < rank (f j)) :
    e = f := by
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra ne
    have lt := he i _ (index_before e f i ne ih) (by simpa using same i)
    have gt := hf i _ (index_before f e i (Ne.symm ne) (fun j hj => (ih j hj).symm))
      (by simpa using (same i).symm)
    simp only [Equiv.apply_symm_apply] at lt gt
    exact (not_lt_of_ge lt.le) gt

theorem fibre_card_bound {X Y : Type*} [DecidableEq Y] [Fintype X] [Nonempty X] (key : X → Y)
    (choices : Finset Y) (mem : ∀ x, key x ∈ choices)
    (bound : ℕ) (fibre : ∀ x, (univ.filter fun z => key z = key x).card * bound ≤ Fintype.card X) :
    bound ≤ choices.card := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  calc
    Fintype.card X * bound =
        (∑ y ∈ choices, (univ.filter fun x => key x = y).card) * bound := by
      rw [← card_eq_sum_card_fiberwise (f := key) (fun x _ => mem x),card_univ]
    _ ≤ ∑ _y ∈ choices, Fintype.card X := by
      rw [sum_mul]
      apply sum_le_sum
      intro y _
      by_cases hy : ∃ x, key x = y
      · obtain ⟨x,rfl⟩ := hy
        exact fibre x
      · simp [show ∀ x, key x ≠ y by simpa using hy]
    _ = _ := by simp [Nat.mul_comm]

variable [LinearOrder α]

theorem sorted_by_rank (s : Finset α) (hs : s.card = k) (level : α → ℕ)
    (r : Fin k → α) (hr : StrictMono r) (mem : ∀ i, r i ∈ s)
    (σ : Equiv.Perm α) (π : Equiv.Perm (Fin k))
    (cmp : ∀ i j, level (r i) = level (r j) → (σ (r i) < σ (r j) ↔ π i < π j)) :
    ∀ i j, i < j → level (sortedPerm s hs σ i) = level (sortedPerm s hs σ j) →
      π ((s.orderIsoOfFin hs).symm (sortedPerm s hs σ i)) <
      π ((s.orderIsoOfFin hs).symm (sortedPerm s hs σ j)) := by
  have he (u : ↥s) : r ((s.orderIsoOfFin hs).symm u) = u.val := by
    rw [orderEmbOfFin_unique hs mem hr]
    exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply u)
  intro i j lt same
  apply (cmp _ _ (by rw [he,he]; exact same)).mp
  rw [he,he]
  exact sortedPerm_mono s hs σ lt

theorem sorted_level_sum (s : Finset α) (hs : s.card = k)
    (σ : Equiv.Perm α) (level : α → ℕ) :
    ∑ i, level (sortedPerm s hs σ i) = ∑ a ∈ s, level a := by
  exact ((sortedPerm s hs σ).sum_comp (fun a => level a.val)).trans (sum_attach s level)

theorem rank_agreement (level : α → ℕ) {s t : Finset α} (hs : s.card = k) (ht : t.card = k)
    (σ τ : Equiv.Perm α) {π ρ : Equiv.Perm (Fin k)} (eq : t = s)
    (he : ∀ i, level (sortedPerm t ht τ i) = level (sortedPerm s hs σ i))
    (hπ : ρ = π)
    (rτ : ∀ i j, i < j → level (sortedPerm t ht τ i) = level (sortedPerm t ht τ j) →
      ρ ((t.orderIsoOfFin ht).symm (sortedPerm t ht τ i)) <
      ρ ((t.orderIsoOfFin ht).symm (sortedPerm t ht τ j)))
    (rσ : ∀ i j, i < j → level (sortedPerm s hs σ i) = level (sortedPerm s hs σ j) →
      π ((s.orderIsoOfFin hs).symm (sortedPerm s hs σ i)) <
      π ((s.orderIsoOfFin hs).symm (sortedPerm s hs σ j))) :
    sortedPerm s hs τ = sortedPerm s hs σ := by
  subst t ρ
  exact listing_unique _ _ (fun a => level a.val) (fun a => π ((s.orderIsoOfFin hs).symm a)) he rτ rσ

theorem union_bound [Fintype α] (level : α → ℕ)
    (s : Equiv.Perm α → Finset α) (hs : ∀ σ, (s σ).card = k)
    (sum : ∀ σ, ∑ a ∈ s σ, level a ≤ 512*k)
    (π : Equiv.Perm α → Equiv.Perm (Fin k)) (fixed : ∀ σ, Fixed k (π σ))
    (rank : ∀ σ i j, i < j →
      level (sortedPerm (s σ) (hs σ) σ i) = level (sortedPerm (s σ) (hs σ) σ j) →
      π σ (((s σ).orderIsoOfFin (hs σ)).symm (sortedPerm (s σ) (hs σ) σ i)) <
      π σ (((s σ).orderIsoOfFin (hs σ)).symm (sortedPerm (s σ) (hs σ) σ j)))
    {M : ℕ}
    (hc : ∀ l : ℕ, (univ.filter (fun a => level a = l)).card ≤ M * 2^l) :
    (k.factorial : ℝ) ≤ Real.exp (2*(M:ℝ)) * (2:ℝ)^(1537*k) * Ffix k := by
  let word (σ : Equiv.Perm α) (i : Fin k) := level (sortedPerm (s σ) (hs σ) σ i)
  let key (σ : Equiv.Perm α) := (s σ,word σ,π σ)
  let choices := univ.image s ×ˢ (univ.image word ×ˢ univ.filter (Fixed k))
  have key_mem : ∀ σ, key σ ∈ choices := fun σ =>
    mem_product.mpr ⟨mem_image_of_mem _ (mem_univ σ),
      mem_product.mpr ⟨mem_image_of_mem _ (mem_univ σ),mem_filter.mpr ⟨mem_univ _,fixed σ⟩⟩⟩
  have fibre (σ : Equiv.Perm α) :
      (univ.filter fun τ => key τ = key σ).card * k.factorial ≤ Fintype.card (Equiv.Perm α) := by
    rw [Fintype.card_perm]
    apply le_trans _ (sortedPerm_card (s σ) (hs σ) (sortedPerm (s σ) (hs σ) σ))
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro τ ht
    obtain ⟨eq,he,hπ⟩ := (show s τ = s σ ∧ word τ = word σ ∧ π τ = π σ by
      simpa only [key,Prod.mk.injEq] using (mem_filter.mp ht).2)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact rank_agreement level (hs σ) (hs τ) σ τ eq (fun i => congrFun he i)
      hπ (rank τ) (rank σ)
  have hnat := fibre_card_bound key choices key_mem k.factorial fibre
  have hfixed : (univ.filter (Fixed k)).card = Ffix k := by
    rw [Ffix,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [choices,card_product,hfixed] at hnat
  have hset := eligible_bound k M level hc (univ.image s) (by
    intro t ht
    obtain ⟨σ,_,rfl⟩ := mem_image.mp ht
    exact sum σ)
  have hword := words_bound k (univ.image word) (by
    intro w hw
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hw
    exact (sorted_level_sum (s σ) (hs σ) σ level).trans_le (sum σ))
  have hcast : (k.factorial : ℝ) ≤ ((univ.image s).card : ℝ) *
      (((univ.image word).card : ℝ) * Ffix k) := by exact_mod_cast hnat
  refine hcast.trans ((mul_le_mul hset (mul_le_mul_of_nonneg_right hword (Nat.cast_nonneg _))
    (by positivity) (by positivity)).trans ?_)
  rw [show 1537*k = 2*(512*k) + 513*k by omega,pow_add,pow_mul (2:ℝ) 2 (512*k),
    show (2:ℝ)^2 = 4 by norm_num]
  exact le_of_eq (by ac_rfl)
#print axioms union_bound
end Gaps.Fac
