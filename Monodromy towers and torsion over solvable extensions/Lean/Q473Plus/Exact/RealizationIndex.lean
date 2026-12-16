import Q473Plus.Exact.Realization
import Q473Plus.Exact.RealizationDepth

namespace Q473Plus.Exact.Words

variable {I R : Type*} [DecidableEq I] [Fintype I] [CommRing R]

def corner (first last : I) : ((I → R) × (I → R)) →+ R where
  toFun z := z.1 first + z.2 last
  map_zero' := by simp
  map_add' := by intros; simp; abel

def readoutImage (first last middle : I) (coeff : I → R) :
    AddSubgroup ((I → R) × (I → R)) where
  carrier := {z | ∃ X Y : Matrix I I R, X.trace = 0 ∧ Y.trace = 0 ∧
    readout first last middle coeff X Y = z}
  zero_mem' := ⟨0,0,by simp,by simp,by ext <;> simp [readout]⟩
  add_mem' := by
    rintro _ _ ⟨X,Y,hx,hy,rfl⟩ ⟨A,B,ha,hb,rfl⟩
    refine ⟨X+A,Y+B,by simp [hx,ha],by simp [hy,hb],?_⟩
    ext <;> simp [readout,mul_add] <;> abel
  neg_mem' := by
    rintro _ ⟨X,Y,hx,hy,rfl⟩
    exact ⟨-X,-Y,by simp [hx],by simp [hy],by ext <;> simp [readout] <;> abel⟩

private theorem top_card (A : Type*) [AddCommGroup A] :
    Nat.card (A ⧸ (⊤ : AddSubgroup A)) = 1 := by
  haveI : Subsingleton (A ⧸ (⊤ : AddSubgroup A)) := by
    constructor
    intro x y
    induction x, y using Quotient.inductionOn₂
    exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_top _)
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

private theorem ker_card {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (sur : Function.Surjective f) :
    Nat.card (A ⧸ f.ker) = Nat.card B := by
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv

theorem readout_index (first last middle : I) (hm : middle ≠ first)
    (hl : middle ≠ last) (coeff : I → R) (s n : ℕ)
    (hc : coeff first = if s ≤ (n + 1) / 2 - 1 then 1 else 0) :
    Nat.card (((I → R) × (I → R)) ⧸ readoutImage first last middle coeff) =
      Nat.card R ^ (if s ≤ (n + 1) / 2 - 1 then 0 else 1 : ℕ) := by
  split
  · rename_i h
    have e : readoutImage first last middle coeff = ⊤ := by
      apply top_unique
      rintro ⟨x,y⟩ _
      exact (readout_binary first last middle hm hl coeff x y s n hc).2 (.inl h)
    rw [e, pow_zero]
    exact top_card _
  · rename_i h
    have e : readoutImage first last middle coeff = (corner (R := R) first last).ker := by
      ext z
      rcases z with ⟨x,y⟩
      change (∃ X Y : Matrix I I R, X.trace = 0 ∧ Y.trace = 0 ∧
        readout first last middle coeff X Y = (x, y)) ↔ x first + y last = 0
      rw [readout_binary first last middle hm hl coeff x y s n hc, or_iff_right h]
    have sur : Function.Surjective (corner (R := R) first last) :=
      fun x => ⟨(fun _ => x, 0), by simp [corner]⟩
    rw [e, pow_one]
    exact ker_card (corner (R := R) first last) sur

theorem readout_word (R : Type*) [CommRing R] {w : ℕ → ℕ} {q r n u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ) :
    ∃ first last middle : Fin n, first.val = 0 ∧ last.val = n - 1 ∧
      middle.val = (n + 1) / 2 - 1 ∧
      Nat.card (((Fin n → R) × (Fin n → R)) ⧸ readoutImage first last middle
        (fun i => leading R ((r * 2 ^ h) / n) n ((r * 2 ^ h) % n) i.val middle.val)) =
      Nat.card R ^ w h := by
  obtain ⟨odd, hn⟩ := denominator hq hu hun cop frac
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let middle : Fin n := ⟨(n + 1) / 2 - 1, by omega⟩
  refine ⟨first, last, middle, rfl, rfl, rfl, ?_⟩
  rw [(orbit bits period hq odd hu hun hr frac h).2.2]
  apply readout_index
  · intro e
    have := congrArg Fin.val e
    simp only [middle,first] at this
    omega
  · intro e
    have := congrArg Fin.val e
    simp only [middle,last] at this
    omega
  · exact first_leading R (Nat.mod_lt _ (by omega : 0 < n)) _ _

end Q473Plus.Exact.Words
