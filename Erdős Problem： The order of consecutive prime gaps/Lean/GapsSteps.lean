import GapsBase
open Filter
namespace Gaps
variable {K k : ℕ}

theorem realizes_of_step {H : Fin K → ℕ} {n : ℕ} {I : Fin (k+1) → Fin K}
    (mono : StrictMono H) (clean : Clean H n) (inc : StrictMono I)
    (sel : ∀ j, I j ∈ selected H n)
    (step : ∀ j : Fin k, ∀ i ∈ selected H n, I j.castSucc < i → i < I j.succ → False) :
    Realizes (n + H (I 0)) (fun j : Fin k => H (I j.succ) - H (I j.castSucc)) := by
  refine ⟨fun j => n + H (I j),rfl,fun _ _ h => Nat.add_lt_add_left (mono (inc h)) _,
    fun j => mem_selected.mp (sel j),fun j => Nat.add_sub_add_left _ _ _,?_⟩
  intro j t lo hi pt
  change n + H (I j.castSucc) < t at lo
  change t < n + H (I j.succ) at hi
  have le : H (I j.succ) ≤ Finset.univ.sup H := Finset.le_sup (f := H) (Finset.mem_univ _)
  obtain ⟨i,eq⟩ := clean (t-n) (by omega) (by rwa [Nat.add_sub_of_le (by omega : n ≤ t)])
  exact step j i (mem_selected.mpr (by rwa [eq, Nat.add_sub_of_le (by omega : n ≤ t)]))
    (mono.lt_iff_lt.mp (by omega)) (mono.lt_iff_lt.mp (by omega))

theorem fixed_to_recurs {H : Fin K → ℕ} {P : Finset (Fin K) → Prop}
    (_mono : StrictMono H) (often : ∀ᶠ N : ℕ in atTop,
      ∃ n ∈ Finset.Ioc N (2*N), Clean H n ∧ P (selected H n)) :
    ∃ S, P S ∧ ∀ B : ℕ, ∃ n, B ≤ n ∧ Clean H n ∧ selected H n = S := by
  classical
  by_contra! h
  have avoid : ∀ S : Finset (Fin K), ∀ᶠ n : ℕ in atTop,
      P S → Clean H n → selected H n ≠ S := by
    intro S
    by_cases hs : P S
    · obtain ⟨a,ha⟩ := h S hs
      exact (eventually_ge_atTop a).mono fun n hn _ => ha n hn
    · exact Eventually.of_forall fun _ hp => (hs hp).elim
  obtain ⟨a,ha⟩ := eventually_atTop.1 (eventually_all.2 avoid)
  obtain ⟨N,hn,hN⟩ := (often.and (eventually_ge_atTop a)).exists
  obtain ⟨n,hn,hc,hp⟩ := hn
  exact ha n (hN.trans (Finset.mem_Ioc.mp hn).1.le) _ hp hc rfl

theorem admissible_of_dvd {H : Fin K → ℕ}
    (div : ∀ p : ℕ, p.Prime → p ≤ K → ∀ i, p ∣ H i) : Admissible H := by
  intro p hp
  by_cases h : p ≤ K
  · refine ⟨1,fun i hi => hp.not_dvd_one ?_⟩
    exact (Nat.dvd_add_left (div p hp h i)).mp hi
  have : NeZero p := ⟨hp.ne_zero⟩
  let S := Finset.univ.image fun i => -(H i : ZMod p)
  have small : S.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ,ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le (by simpa using lt_of_not_ge h)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨b.val,fun i hi => hb (Finset.mem_image.mpr ⟨i,Finset.mem_univ _, ?_⟩)⟩
  have eq := (ZMod.natCast_eq_zero_iff (b.val + H i) p).mpr hi
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at eq
  exact (eq_neg_of_add_eq_zero_left eq).symm

theorem Ffix_le_F (k : ℕ) : Ffix k ≤ F k := by
  apply Nat.card_le_card_of_injective (fun π : {π // Fixed k π} =>
    (⟨π.val,by
      obtain ⟨d,hd,recurs⟩ := π.property
      intro B
      obtain ⟨p,hp,h⟩ := recurs B
      exact ⟨p,hp,d,hd,h⟩⟩ : {π // @Recurring k π}))
  exact fun _ _ h => Subtype.ext (congrArg (fun x : {π // @Recurring k π} => x.val) h)

theorem F_le_factorial (k : ℕ) : F k ≤ k.factorial := by
  have eq : Nat.card (Equiv.Perm (Fin k)) = k.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [← eq]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

#print axioms realizes_of_step
#print axioms fixed_to_recurs
#print axioms admissible_of_dvd
end Gaps
